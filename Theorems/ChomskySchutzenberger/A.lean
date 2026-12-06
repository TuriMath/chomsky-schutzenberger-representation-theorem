import Mathlib.Computability.ContextFreeGrammar
import Mathlib.Computability.DFA

/-!
# Chomsky–Schützenberger representation theorem — statement A (Noether)

Source: Wikipedia, "Chomsky–Schützenberger representation theorem" (Notation, Theorem),
after Chomsky–Schützenberger (1963). Quoted in TuriMath/chomsky-schutzenberger-representation-theorem#1.

Choices:
* Matched alphabet `T ∪ T̄` is `T ⊕ T`: `Sum.inl t` is the opening bracket `t`,
  `Sum.inr t` is the closing bracket `t̄`. Two disjoint copies of `T`, so equal-sized.
* `T : Type` with `[Fintype T]`: finitely many bracket types (possibly none).
* `D_T` is the inductive predicate `IsDyck T`: smallest set containing `[]`, closed under
  concatenation and under `w ↦ t w t̄` (same type `t` opens and closes).
* "context-free" is Mathlib's `Language.IsContextFree` (a `ContextFreeGrammar`: finite `Finset`
  of rules; the nonterminals used are therefore finitely many).
* "regular" is Mathlib's `Language.IsRegular` (DFA with a `Fintype` state type).
* A homomorphism `(T ∪ T̄)* → Σ*` is determined by its values on letters,
  `h : T ⊕ T → List Σ` (a letter may map to `[]`); on words it is `List.flatMap h`.
* Σ is `α : Type` with `[Fintype α]` (finite alphabet). `Type` rather than `Type u`:
  every finite alphabet is in bijection with one in `Type`.
-/

namespace TuriMath.ChomskySchutzenberger.A

/-- The typed Dyck language `D_T` over the matched alphabet `T ⊕ T`
(`inl t` = opening bracket `t`, `inr t` = closing bracket `t̄`):
the correctly nested words. -/
inductive IsDyck (T : Type) : List (T ⊕ T) → Prop
  /-- The empty word is correctly nested. -/
  | nil : IsDyck T []
  /-- Concatenation of correctly nested words is correctly nested. -/
  | append {u v : List (T ⊕ T)} : IsDyck T u → IsDyck T v → IsDyck T (u ++ v)
  /-- Wrapping a correctly nested word in a matching pair `t … t̄`. -/
  | wrap (t : T) {w : List (T ⊕ T)} : IsDyck T w → IsDyck T (Sum.inl t :: w ++ [Sum.inr t])

/-- The typed Dyck language as a `Language`. -/
def dyck (T : Type) : Language (T ⊕ T) := {w | IsDyck T w}

/-- The image `h(D_T ∩ R)` of the homomorphism determined by `h` on letters. -/
def homImage {T α : Type} (h : T ⊕ T → List α) (R : Language (T ⊕ T)) : Language α :=
  {x | ∃ w, w ∈ dyck T ∧ w ∈ R ∧ w.flatMap h = x}

/-- **Chomsky–Schützenberger representation theorem.**

* "A language L over the alphabet Σ"            ↦ `α : Type`, `[Fintype α]`, `L : Language α`
* "is context-free"                               ↦ `L.IsContextFree`
* "if and only if"                                ↦ `↔`
* "there exists a matched alphabet T ∪ T̄"        ↦ `∃ (T : Type) (_ : Fintype T)`, alphabet `T ⊕ T`
* "a regular language R over T ∪ T̄"              ↦ `∃ R : Language (T ⊕ T)`, `R.IsRegular`
* "a homomorphism h : (T ∪ T̄)* → Σ*"             ↦ `∃ h : T ⊕ T → List α` (extended by `flatMap`)
* "such that L = h(D_T ∩ R)"                      ↦ `L = homImage h R`
  (`homImage h R = {w.flatMap h | w ∈ dyck T ∩ R}`, `dyck T` = `D_T`)
-/
def Statement : Prop :=
  ∀ (α : Type) [Fintype α] (L : Language α),
    L.IsContextFree ↔
      ∃ (T : Type) (_ : Fintype T) (R : Language (T ⊕ T)) (h : T ⊕ T → List α),
        R.IsRegular ∧ L = homImage h R

/-! ## Sanity section

The only hypothesis on the outer quantifier is `[Fintype α]`; it is satisfiable (`α := Unit`).
Below: the right-hand side's ingredients can be instantiated, and `IsDyck` is neither empty
nor everything (it accepts `t t̄` and rejects the lone `t` and `t̄ t`). -/

/-- The hypotheses hold together: a finite alphabet and a language over it. -/
example : ∃ (α : Type) (_ : Fintype α) (_ : Language α), True := ⟨Unit, inferInstance, (0 : Language Unit), trivial⟩

/-- A finite matched alphabet and a regular language over it exist (the full language). -/
example : ∃ (T : Type) (_ : Fintype T) (R : Language (T ⊕ T)), R.IsRegular ∧ R = Set.univ := by
  refine ⟨Unit, inferInstance, Set.univ, ⟨Unit, inferInstance, ⟨fun _ _ => (), (), Set.univ⟩, ?_⟩, rfl⟩
  ext x
  simp [DFA.accepts, DFA.acceptsFrom]

/-- `t t̄` is in `D_T`. -/
example : [Sum.inl (), Sum.inr ()] ∈ dyck Unit := IsDyck.wrap () (w := []) IsDyck.nil

/-- `t (t t̄) t̄ (t t̄)` is in `D_T`. -/
example : [Sum.inl 0, Sum.inl 1, Sum.inr 1, Sum.inr 0, Sum.inl 1, Sum.inr 1] ∈ dyck (Fin 2) :=
  IsDyck.append (u := [Sum.inl 0, Sum.inl 1, Sum.inr 1, Sum.inr 0]) (v := [Sum.inl 1, Sum.inr 1])
    (IsDyck.wrap 0 (w := [Sum.inl 1, Sum.inr 1]) (IsDyck.wrap 1 (w := []) IsDyck.nil))
    (IsDyck.wrap 1 (w := []) IsDyck.nil)

/-- Bracket balance: depth (opens minus closes) of a word. -/
def depth {T : Type} (w : List (T ⊕ T)) : ℤ :=
  (w.map fun s => Sum.elim (fun _ => (1 : ℤ)) (fun _ => -1) s).sum

theorem depth_nil {T : Type} : depth ([] : List (T ⊕ T)) = 0 := rfl

theorem depth_append {T : Type} (u v : List (T ⊕ T)) : depth (u ++ v) = depth u + depth v := by
  simp [depth]

theorem depth_cons_inl {T : Type} (t : T) (w : List (T ⊕ T)) :
    depth (Sum.inl t :: w) = 1 + depth w := by
  simp [depth]

theorem depth_take_single_inr {T : Type} (t : T) (k : ℕ) :
    -1 ≤ depth (([Sum.inr t] : List (T ⊕ T)).take k) := by
  cases k <;> simp [depth]

/-- Every prefix of a Dyck word has nonnegative depth and the whole word has depth 0. -/
theorem isDyck_depth {T : Type} {w : List (T ⊕ T)} (hw : IsDyck T w) :
    depth w = 0 ∧ ∀ n, 0 ≤ depth (w.take n) := by
  induction hw with
  | nil => simp [depth]
  | @append u v _ _ hu hv =>
    refine ⟨by rw [depth_append]; omega, fun n => ?_⟩
    rw [List.take_append, depth_append]
    by_cases hn : n ≤ u.length
    · have : n - u.length = 0 := by omega
      rw [this, List.take_zero, depth_nil]
      have := hu.2 n
      omega
    · rw [List.take_of_length_le (by omega)]
      have := hv.2 (n - u.length)
      omega
  | @wrap t w _ ih =>
    refine ⟨?_, fun n => ?_⟩
    · rw [List.cons_append, depth_cons_inl, depth_append, ih.1]
      simp [depth]
    · cases n with
      | zero => simp [depth]
      | succ k =>
        rw [List.cons_append, List.take_succ_cons, depth_cons_inl, List.take_append,
          depth_append]
        have := ih.2 k
        have := depth_take_single_inr t (k - w.length)
        omega

/-- A lone opening bracket is not correctly nested. -/
example : [Sum.inl ()] ∉ dyck Unit := fun h => by
  have := (isDyck_depth h).1
  simp [depth] at this

/-- `t̄ t` (close before open) is not correctly nested. -/
example : [Sum.inr (), Sum.inl ()] ∉ dyck Unit := fun h => by
  have := (isDyck_depth h).2 1
  simp [depth] at this

/-- Each bracket type is balanced on its own in a Dyck word. -/
theorem isDyck_depth_filter {T : Type} [DecidableEq T] (t₀ : T) {w : List (T ⊕ T)}
    (hw : IsDyck T w) : depth (w.filter fun s => Sum.elim id id s = t₀) = 0 := by
  induction hw with
  | nil => rfl
  | append _ _ hu hv => rw [List.filter_append, depth_append, hu, hv]; rfl
  | @wrap t w _ ih =>
    rw [List.cons_append, List.filter_cons, List.filter_append]
    by_cases ht : t = t₀
    · subst ht; simpa [depth] using ih
    · simpa [ht, depth] using ih

/-- Brackets must close with the type that opened them: `t₀ t̄₁` is not in `D_T`. -/
example : [Sum.inl (0 : Fin 2), Sum.inr 1] ∉ dyck (Fin 2) := fun h => by
  have := isDyck_depth_filter 0 h
  simp [depth] at this

end TuriMath.ChomskySchutzenberger.A
