import Mathlib

/-!
# Chomsky–Schützenberger representation theorem — statement B (Gauss, blind)

Source (TuriMath/chomsky-schutzenberger-representation-theorem#1, quoting Wikipedia,
after Chomsky–Schützenberger 1963 and Autebert–Berstel–Boasson 1997):

> A language L over the alphabet Σ is context-free if and only if there exists
> a matched alphabet T ∪ T̄, a regular language R over T ∪ T̄, and a homomorphism
> h : (T ∪ T̄)* → Σ* such that L = h(D_T ∩ R).

This version is deliberately elementary: every notion is spelled out by hand with
`Fin` indices and lists, instead of Mathlib's `ContextFreeGrammar` / `DFA`.

## Mapping, source → Lean (one line each)
* "language L over the alphabet Σ" ↦ `α : Type` with `[Fintype α]` (Σ finite), `L : Language α`
  (a set of finite words `List α`).
* "L is context-free" ↦ `IsCF L`: some grammar with `n` nonterminals `Fin n`, a finite list of
  rules `N → (word over Fin n ⊕ α)`, and a start symbol `S`, generates exactly `L`.
  "Generates" is given by derivation trees (`Gen`), not by rewriting steps.
* "a matched alphabet T ∪ T̄" ↦ `m : ℕ` bracket types `T = Fin m` (m = 0 allowed); the alphabet is
  `Fin m ⊕ Fin m`, `Sum.inl t` = opening bracket t, `Sum.inr t` = closing bracket t̄.
* "D_T = correctly nested words" ↦ `IsDyck u`: reading `u` left to right with a stack of open
  brackets, every closing bracket pops a matching opening one and the stack ends empty.
* "a regular language R over T ∪ T̄" ↦ a DFA with `q` states `Fin q`, start state `s`,
  transition `δ`, accepting set `acc : Finset (Fin q)`; `R = { u | DFAAccepts s δ acc u }`.
* "a homomorphism h : (T ∪ T̄)* → Σ*" ↦ `h : Fin m ⊕ Fin m → List α` on letters (a letter may go
  to `[]`), extended to words by `u.flatMap h`.
* "L = h(D_T ∩ R)" ↦ `∀ w, w ∈ L ↔ ∃ u, IsDyck u ∧ DFAAccepts s δ acc u ∧ u.flatMap h = w`.
* "if and only if" ↦ the `↔` in `Statement`; the existential is over `m`, `q, s, δ, acc` and `h`.
-/

namespace TuriMath.ChomskySchutzenberger.B

/-! ## Context-free grammars, by derivation trees -/

/-- `Gen rules xs w`: the sentential form `xs` (nonterminals `Sum.inl N`, terminals `Sum.inr a`)
derives the terminal word `w`. A terminal yields itself; a nonterminal `N` yields whatever the
right-hand side of one of its rules yields; a sequence yields the concatenation. -/
inductive Gen {α : Type} {n : ℕ} (rules : List (Fin n × List (Fin n ⊕ α))) :
    List (Fin n ⊕ α) → List α → Prop
  | nil : Gen rules [] []
  | term (a : α) {xs : List (Fin n ⊕ α)} {w : List α} :
      Gen rules xs w → Gen rules (Sum.inr a :: xs) (a :: w)
  | nonterm (N : Fin n) (rhs : List (Fin n ⊕ α)) {xs : List (Fin n ⊕ α)} {u v : List α} :
      (N, rhs) ∈ rules → Gen rules rhs u → Gen rules xs v → Gen rules (Sum.inl N :: xs) (u ++ v)

/-- `L` is context-free: some grammar (finitely many nonterminals `Fin n`, a finite list of
rules, a start symbol `S`) generates exactly `L`. -/
def IsCF {α : Type} (L : Language α) : Prop :=
  ∃ (n : ℕ) (rules : List (Fin n × List (Fin n ⊕ α))) (S : Fin n),
    ∀ w : List α, w ∈ L ↔ Gen rules [Sum.inl S] w

/-! ## The typed Dyck language, by a stack -/

/-- Run the bracket stack over a word. `Sum.inl t` pushes `t`; `Sum.inr t` must find `t` on top
and pops it, otherwise the run fails (`none`). -/
def dyckRun {m : ℕ} : List (Fin m) → List (Fin m ⊕ Fin m) → Option (List (Fin m))
  | st, [] => some st
  | st, Sum.inl t :: u => dyckRun (t :: st) u
  | [], Sum.inr _ :: _ => none
  | t' :: st, Sum.inr t :: u => if t' = t then dyckRun st u else none

/-- `u` is in the typed Dyck language `D_T` (T = `Fin m`): correctly nested brackets. -/
def IsDyck {m : ℕ} (u : List (Fin m ⊕ Fin m)) : Prop :=
  dyckRun [] u = some []

instance {m : ℕ} (u : List (Fin m ⊕ Fin m)) : Decidable (IsDyck u) :=
  inferInstanceAs (Decidable (dyckRun [] u = some []))

/-! ## Regular languages, by a finite DFA -/

/-- The DFA with states `Fin q`, start `s`, transition `δ`, accepting states `acc` accepts `u`. -/
def DFAAccepts {β : Type} {q : ℕ} (s : Fin q) (δ : Fin q → β → Fin q) (acc : Finset (Fin q))
    (u : List β) : Prop :=
  u.foldl δ s ∈ acc

instance {β : Type} {q : ℕ} (s : Fin q) (δ : Fin q → β → Fin q) (acc : Finset (Fin q))
    (u : List β) : Decidable (DFAAccepts s δ acc u) :=
  inferInstanceAs (Decidable (u.foldl δ s ∈ acc))

/-! ## The statement -/

/-- **Chomsky–Schützenberger.** For every finite alphabet `α` and language `L` over it:
`L` is context-free iff `L = h(D_T ∩ R)` for some bracket types `T = Fin m`, some regular `R`
over `Fin m ⊕ Fin m` (a DFA with `q` states), and some letter-to-word homomorphism `h`. -/
def Statement : Prop :=
  ∀ (α : Type) [Fintype α] (L : Language α),
    IsCF L ↔
      ∃ (m q : ℕ) (s : Fin q) (δ : Fin q → (Fin m ⊕ Fin m) → Fin q) (acc : Finset (Fin q))
        (h : Fin m ⊕ Fin m → List α),
        ∀ w : List α, w ∈ L ↔ ∃ u : List (Fin m ⊕ Fin m),
          IsDyck u ∧ DFAAccepts s δ acc u ∧ u.flatMap h = w

/-! ## Sanity section -/

/-! ### Concrete checks of the Dyck language (T = Fin 2: think `(` `)` = type 0, `[` `]` = type 1) -/

-- `( [ ] )` is correctly nested.
example : IsDyck ([Sum.inl 0, Sum.inl 1, Sum.inr 1, Sum.inr 0] : List (Fin 2 ⊕ Fin 2)) := by
  decide
-- `( ) [ ]` is correctly nested.
example : IsDyck ([Sum.inl 0, Sum.inr 0, Sum.inl 1, Sum.inr 1] : List (Fin 2 ⊕ Fin 2)) := by
  decide
-- the empty word is in D_T, even with no bracket types at all (m = 0).
example : IsDyck ([] : List (Fin 0 ⊕ Fin 0)) := by decide
-- `( ]` is not: the types must match.
example : ¬ IsDyck ([Sum.inl 0, Sum.inr 1] : List (Fin 2 ⊕ Fin 2)) := by decide
-- `( [ ) ]` is not: crossing brackets.
example : ¬ IsDyck ([Sum.inl 0, Sum.inl 1, Sum.inr 0, Sum.inr 1] : List (Fin 2 ⊕ Fin 2)) := by
  decide
-- `( (` is not: unclosed.
example : ¬ IsDyck ([Sum.inl 0, Sum.inl 0] : List (Fin 2 ⊕ Fin 2)) := by decide
-- `) (` is not: closes before opening.
example : ¬ IsDyck ([Sum.inr 0, Sum.inl 0] : List (Fin 1 ⊕ Fin 1)) := by decide

/-! ### Concrete checks of grammars: S → a S b | ε over Σ = Bool (a = true, b = false) -/

/-- The grammar `S → a S b | ε` for `{aⁿbⁿ}`, with one nonterminal. -/
def anbn : List (Fin 1 × List (Fin 1 ⊕ Bool)) :=
  [(0, [Sum.inr true, Sum.inl 0, Sum.inr false]), (0, [])]

-- S ⇒ ε.
example : Gen anbn [Sum.inl 0] [] := by
  have h := Gen.nonterm (rules := anbn) 0 [] (by simp [anbn]) Gen.nil Gen.nil
  simpa using h

-- S ⇒ aSb ⇒ aaSbb ⇒ aabb.
example : Gen anbn [Sum.inl 0] [true, true, false, false] := by
  have r1 : ((0 : Fin 1), [Sum.inr true, Sum.inl 0, Sum.inr false]) ∈ anbn := by simp [anbn]
  have r2 : ((0 : Fin 1), ([] : List (Fin 1 ⊕ Bool))) ∈ anbn := by simp [anbn]
  have gb : Gen anbn [Sum.inr false] [false] := Gen.term false Gen.nil
  -- `S b` ⇒ `b`
  have t1 : Gen anbn [Sum.inl 0, Sum.inr false] [false] := by
    simpa using Gen.nonterm 0 [] r2 Gen.nil gb
  -- `a S b` ⇒ `ab`
  have rhs1 : Gen anbn [Sum.inr true, Sum.inl 0, Sum.inr false] [true, false] := Gen.term true t1
  -- `S b` ⇒ `abb`
  have t2 : Gen anbn [Sum.inl 0, Sum.inr false] [true, false, false] := by
    simpa using Gen.nonterm 0 _ r1 rhs1 gb
  have rhs2 : Gen anbn [Sum.inr true, Sum.inl 0, Sum.inr false] [true, true, false, false] :=
    Gen.term true t2
  simpa using Gen.nonterm 0 _ r1 rhs2 Gen.nil

-- With no rules at all, nothing is generated (so the empty language is context-free).
example (w : List Bool) : ¬ Gen ([] : List (Fin 1 × List (Fin 1 ⊕ Bool))) [Sum.inl 0] w := by
  intro hw
  cases hw with
  | nonterm _ _ hmem _ _ => simp at hmem

/-! ### Concrete checks of DFAs and homomorphisms -/

-- A 2-state DFA over `Fin 1 ⊕ Fin 1` that flips state on each letter accepts the even words.
example : DFAAccepts (β := Fin 1 ⊕ Fin 1) (0 : Fin 2) (fun i _ => i + 1) {0}
    [Sum.inl 0, Sum.inr 0] := by decide
example : ¬ DFAAccepts (β := Fin 1 ⊕ Fin 1) (0 : Fin 2) (fun i _ => i + 1) {0}
    [Sum.inl 0] := by decide

-- h(`(`) = a, h(`)`) = b sends `( ( ) )` to aabb.
example : ([Sum.inl 0, Sum.inl 0, Sum.inr 0, Sum.inr 0] : List (Fin 1 ⊕ Fin 1)).flatMap
    (fun x => Sum.elim (fun _ => [true]) (fun _ => [false]) x) = [true, true, false, false] := by
  decide

/-! ### Both sides of the `↔` can hold together: the empty language over `Bool` -/

-- The empty language is context-free (one nonterminal, no rules) ...
example : IsCF (0 : Language Bool) := by
  refine ⟨1, [], 0, fun w => ?_⟩
  constructor
  · intro hw; exact absurd hw (Language.notMem_zero w)
  · intro hw
    cases hw with
    | nonterm _ _ hmem _ _ => simp at hmem

-- ... and it is h(D_T ∩ R) with T = Fin 1, R = ∅ (a 1-state DFA with no accepting state).
example : ∃ (m q : ℕ) (s : Fin q) (δ : Fin q → (Fin m ⊕ Fin m) → Fin q) (acc : Finset (Fin q))
    (h : Fin m ⊕ Fin m → List Bool),
    ∀ w : List Bool, w ∈ (0 : Language Bool) ↔ ∃ u : List (Fin m ⊕ Fin m),
      IsDyck u ∧ DFAAccepts s δ acc u ∧ u.flatMap h = w := by
  refine ⟨1, 1, 0, fun i _ => i, ∅, fun _ => [], fun w => ?_⟩
  constructor
  · intro hw; exact absurd hw (Language.notMem_zero w)
  · rintro ⟨u, -, hacc, -⟩
    simp [DFAAccepts] at hacc

-- A non-trivial witness: `( )` lies in D_T ∩ R for the "even length" DFA and maps to ab.
example : ∃ u : List (Fin 1 ⊕ Fin 1), IsDyck u ∧
    DFAAccepts (0 : Fin 2) (fun i _ => i + 1) {0} u ∧
    u.flatMap (fun x => Sum.elim (fun _ => [true]) (fun _ => [false]) x) = [true, false] :=
  ⟨[Sum.inl 0, Sum.inr 0], by decide, by decide, by decide⟩

end TuriMath.ChomskySchutzenberger.B
