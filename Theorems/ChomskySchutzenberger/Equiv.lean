import Theorems.ChomskySchutzenberger.A
import Theorems.ChomskySchutzenberger.B

namespace TuriMath.ChomskySchutzenberger


/-!
# Chomsky–Schützenberger: statements A and B are equivalent (Euler)

`A.Statement ↔ B.Statement`, by matching components, never by proving either side:
* `A.IsDyck (Fin m)` (inductive) ↔ `B.IsDyck` (stack run), up to relabelling `T ≃ Fin m`;
* `Language.IsRegular` ↔ finite `Fin q` DFA, up to relabelling of states and letters;
* `Language.IsContextFree` (Mathlib grammar, rewriting) ↔ `B.IsCF` (derivation trees, `Fin n`
  nonterminals; nonterminals are restricted to the finitely many used ones);
* the homomorphism and image are the same `flatMap`.
-/

/-! ## Dyck languages -/

section Dyck

theorem dyckRun_append {m : ℕ} (st : List (Fin m)) (u v : List (Fin m ⊕ Fin m)) :
    B.dyckRun st (u ++ v) = (B.dyckRun st u).bind (fun st' => B.dyckRun st' v) := by
  induction u generalizing st with
  | nil => simp [B.dyckRun]
  | cons x u ih =>
    rcases x with t | t
    · simp [B.dyckRun, ih]
    · cases st with
      | nil => simp [B.dyckRun]
      | cons t' st =>
        by_cases h : t' = t <;> simp [B.dyckRun, h, ih]

theorem dyckRun_frame {m : ℕ} (u : List (Fin m ⊕ Fin m)) :
    ∀ (s s' st : List (Fin m)), B.dyckRun s u = some s' → B.dyckRun (s ++ st) u = some (s' ++ st) := by
  induction u with
  | nil => intro s s' st h; simp [B.dyckRun] at h; simp [B.dyckRun, h]
  | cons x u ih =>
    intro s s' st h
    rcases x with t | t
    · simp only [B.dyckRun] at h ⊢
      exact ih (t :: s) s' st h
    · cases s with
      | nil => simp [B.dyckRun] at h
      | cons t' s =>
        by_cases ht : t' = t
        · subst ht
          simp only [List.cons_append, B.dyckRun, ite_true] at h ⊢
          exact ih s s' st h
        · simp [B.dyckRun, ht] at h

theorem isDyck_of_A {m : ℕ} {w : List (Fin m ⊕ Fin m)} (hw : A.IsDyck (Fin m) w) : B.IsDyck w := by
  induction hw with
  | nil => rfl
  | append _ _ hu hv =>
    unfold B.IsDyck at *
    rw [dyckRun_append, hu]; simpa using hv
  | @wrap t w _ ih =>
    unfold B.IsDyck at *
    have := dyckRun_frame w [] [] [t] ih
    simp only [List.nil_append] at this
    simp [B.dyckRun, dyckRun_append, this]

/-- Insert an adjacent pair into a Dyck word anywhere. -/
theorem A_insert {T : Type} (t : T) :
    ∀ {a b : List (T ⊕ T)}, A.IsDyck T (a ++ b) → A.IsDyck T (a ++ [Sum.inl t, Sum.inr t] ++ b) := by
  intro a b h
  generalize hab : a ++ b = c at h
  induction h generalizing a b with
  | nil =>
    simp at hab; obtain ⟨rfl, rfl⟩ := hab
    simpa using A.IsDyck.wrap t (w := []) A.IsDyck.nil
  | @append u v hu hv ihu ihv =>
    rcases List.append_eq_append_iff.1 hab with ⟨c, hc1, hc2⟩ | ⟨c, hc1, hc2⟩
    · -- u = a ++ c, b = c ++ v
      have := ihu (a := a) (b := c) hc1.symm
      have h2 := A.IsDyck.append this hv
      subst hc2
      simpa [List.append_assoc] using h2
    · -- a = u ++ c, v = c ++ b
      have := ihv (a := c) (b := b) hc2.symm
      have h2 := A.IsDyck.append hu this
      subst hc1
      simpa [List.append_assoc] using h2
  | @wrap t' w hw ih =>
    cases a with
    | nil =>
      simp at hab; subst hab
      have := A.IsDyck.append (A.IsDyck.wrap t (w := []) A.IsDyck.nil) (A.IsDyck.wrap t' hw)
      simpa using this
    | cons x a' =>
      simp only [List.cons_append, List.cons.injEq] at hab
      obtain ⟨rfl, hab⟩ := hab
      by_cases hb : b = []
      · subst hb
        have := A.IsDyck.append (A.IsDyck.wrap t' hw) (A.IsDyck.wrap t (w := []) A.IsDyck.nil)
        rw [List.append_nil] at hab
        subst hab
        simpa [List.append_assoc] using this
      · obtain ⟨b', b'', hbb⟩ : ∃ b' b'', b = b' ++ [b''] := ⟨b.dropLast, b.getLast hb, (List.dropLast_append_getLast hb).symm⟩
        subst hbb
        have h1 : a' ++ b' = w ∧ b'' = Sum.inr t' := by
          have : (a' ++ b') ++ [b''] = w ++ [Sum.inr t'] := by simpa [List.append_assoc] using hab
          simpa using List.append_inj' this rfl
        obtain ⟨h1, rfl⟩ := h1
        have := A.IsDyck.wrap t' (ih (a := a') (b := b') h1)
        simpa [List.append_assoc] using this

/-- Opens of a stack, bottom first. -/
def pre {m : ℕ} (st : List (Fin m)) : List (Fin m ⊕ Fin m) := st.reverse.map Sum.inl
/-- Closes of a stack, top first. -/
def post {m : ℕ} (st : List (Fin m)) : List (Fin m ⊕ Fin m) := st.map Sum.inr

theorem ctx_dyck {m : ℕ} (s : List (Fin m)) :
    ∀ {x : List (Fin m ⊕ Fin m)}, A.IsDyck (Fin m) x → A.IsDyck (Fin m) (pre s ++ x ++ post s) := by
  induction s with
  | nil => intro x hx; simpa [pre, post] using hx
  | cons t s ih =>
    intro x hx
    have := ih (A.IsDyck.wrap t hx)
    simpa [pre, post, List.append_assoc] using this

theorem dyck_of_run {m : ℕ} (u : List (Fin m ⊕ Fin m)) :
    ∀ (st st' : List (Fin m)), B.dyckRun st u = some st' → A.IsDyck (Fin m) (pre st ++ u ++ post st') := by
  induction u with
  | nil =>
    intro st st' h
    simp [B.dyckRun] at h; subst h
    simpa using ctx_dyck st A.IsDyck.nil
  | cons x u ih =>
    intro st st' h
    rcases x with t | t
    · have := ih (t :: st) st' (by simpa [B.dyckRun] using h)
      simpa [pre, List.append_assoc] using this
    · cases st with
      | nil => simp [B.dyckRun] at h
      | cons t' s =>
        by_cases ht : t' = t
        · subst ht
          have h' : B.dyckRun s u = some st' := by simpa [B.dyckRun] using h
          have := A_insert t' (a := pre s) (b := u ++ post st') (by simpa [List.append_assoc] using ih s st' h')
          simpa [pre, List.append_assoc] using this
        · simp [B.dyckRun, ht] at h

theorem isDyck_to_A {m : ℕ} {w : List (Fin m ⊕ Fin m)} (hw : B.IsDyck w) : A.IsDyck (Fin m) w := by
  simpa [pre, post] using dyck_of_run w [] [] hw

theorem isDyck_map {T U : Type} (f : T → U) {w : List (T ⊕ T)} (hw : A.IsDyck T w) :
    A.IsDyck U (w.map (Sum.map f f)) := by
  induction hw with
  | nil => exact A.IsDyck.nil
  | append _ _ hu hv => simpa using A.IsDyck.append hu hv
  | wrap t _ ih => simpa using A.IsDyck.wrap (f t) ih

/-- Dyck words correspond under relabelling by an equivalence `T ≃ Fin m`. -/
theorem isDyck_iff {T : Type} {m : ℕ} (e : T ≃ Fin m) (w : List (T ⊕ T)) :
    A.IsDyck T w ↔ B.IsDyck (w.map (Sum.map e e)) := by
  constructor
  · intro h; exact isDyck_of_A (isDyck_map e h)
  · intro h
    have := isDyck_map e.symm (isDyck_to_A h)
    have hc : Sum.map e.symm e.symm ∘ Sum.map e e = (id : T ⊕ T → T ⊕ T) := by
      ext x; cases x <;> simp
    rwa [List.map_map, hc, List.map_id] at this

end Dyck

/-! ## Regular languages -/

section Regular

theorem regular_iff {T : Type} {m : ℕ} (e : T ≃ Fin m) (R : Language (T ⊕ T)) :
    R.IsRegular ↔ ∃ (q : ℕ) (s : Fin q) (δ : Fin q → (Fin m ⊕ Fin m) → Fin q) (acc : Finset (Fin q)),
      ∀ u : List (T ⊕ T), u ∈ R ↔ B.DFAAccepts s δ acc (u.map (Sum.map e e)) := by
  classical
  constructor
  · rintro ⟨σ, hσ, M, rfl⟩
    let f : σ ≃ Fin (Fintype.card σ) := Fintype.equivFin σ
    refine ⟨Fintype.card σ, f M.start,
      fun i y => f (M.step (f.symm i) (Sum.map e.symm e.symm y)),
      Finset.univ.filter (fun i => f.symm i ∈ M.accept), fun u => ?_⟩
    have key : ∀ (u : List (T ⊕ T)) (i : σ),
        (u.map (Sum.map e e)).foldl (fun i y => f (M.step (f.symm i) (Sum.map e.symm e.symm y))) (f i)
          = f (M.evalFrom i u) := by
      intro u
      induction u with
      | nil => intro i; simp [DFA.evalFrom_nil]
      | cons x u ih =>
        intro i
        have hx : Sum.map e.symm e.symm (Sum.map e e x) = x := by cases x <;> simp
        simp only [List.map_cons, List.foldl_cons, Equiv.symm_apply_apply, hx, DFA.evalFrom_cons]
        exact ih _
    rw [DFA.mem_accepts]
    unfold B.DFAAccepts DFA.eval
    rw [key]
    simp
  · rintro ⟨q, s, δ, acc, h⟩
    refine ⟨Fin q, inferInstance, ⟨fun i x => δ i (Sum.map e e x), s, {i | i ∈ acc}⟩, ?_⟩
    ext u
    rw [DFA.mem_accepts, h]
    unfold B.DFAAccepts DFA.eval DFA.evalFrom
    rw [List.foldl_map]
    rfl

end Regular

section CF

/-- Derivation trees over an arbitrary nonterminal type `N`. -/
inductive GenN {α N : Type} (rules : List (N × List (N ⊕ α))) :
    List (N ⊕ α) → List α → Prop
  | nil : GenN rules [] []
  | term (a : α) {xs : List (N ⊕ α)} {w : List α} :
      GenN rules xs w → GenN rules (Sum.inr a :: xs) (a :: w)
  | nonterm (X : N) (rhs : List (N ⊕ α)) {xs : List (N ⊕ α)} {u v : List α} :
      (X, rhs) ∈ rules → GenN rules rhs u → GenN rules xs v → GenN rules (Sum.inl X :: xs) (u ++ v)

variable {α N : Type} {R : List (N × List (N ⊕ α))}

theorem GenN.append_of {a b : List (N ⊕ α)} {u v : List α} (ha : GenN R a u) (hb : GenN R b v) :
    GenN R (a ++ b) (u ++ v) := by
  induction ha with
  | nil => simpa using hb
  | term x _ ih => simpa using GenN.term x ih
  | nonterm X rhs hm h1 h2 _ ih => simpa using GenN.nonterm X rhs hm h1 ih

theorem GenN.append_split {w : List α} :
    ∀ {a b : List (N ⊕ α)}, GenN R (a ++ b) w → ∃ u v, w = u ++ v ∧ GenN R a u ∧ GenN R b v := by
  intro a
  induction a generalizing w with
  | nil => intro b h; exact ⟨[], w, by simp, GenN.nil, by simpa using h⟩
  | cons x a ih =>
    intro b h
    rw [List.cons_append] at h
    rcases x with X | c
    · cases h with
      | nonterm _ rhs hm h1 h2 =>
        obtain ⟨u', v', rfl, hu, hv⟩ := ih h2
        exact ⟨_ ++ u', v', by simp, GenN.nonterm X rhs hm h1 hu, hv⟩
    · cases h with
      | term _ h2 =>
        obtain ⟨u', v', rfl, hu, hv⟩ := ih h2
        exact ⟨c :: u', v', by simp, GenN.term c hu, hv⟩

theorem GenN.of_terminals (w : List α) : GenN R (w.map Sum.inr) w := by
  induction w with
  | nil => exact GenN.nil
  | cons a w ih => exact GenN.term a ih

/-! Bridge to Mathlib's grammars -/

def toSum : Symbol α N → N ⊕ α
  | .terminal a => Sum.inr a
  | .nonterminal X => Sum.inl X

def ofSum : N ⊕ α → Symbol α N
  | Sum.inr a => .terminal a
  | Sum.inl X => .nonterminal X

@[simp] theorem toSum_ofSum (x : N ⊕ α) : toSum (ofSum x) = x := by cases x <;> rfl
@[simp] theorem ofSum_toSum (x : Symbol α N) : ofSum (toSum x) = x := by cases x <;> rfl

variable {g : ContextFreeGrammar α}

/-- `R` lists exactly the rules of `g`. -/
def RulesOf (g : ContextFreeGrammar α) (R : List (g.NT × List (g.NT ⊕ α))) : Prop :=
  ∀ X rhs, (X, rhs) ∈ R ↔ ∃ r ∈ g.rules, r.input = X ∧ r.output.map toSum = rhs

theorem derives_to_gen {R : List (g.NT × List (g.NT ⊕ α))} (hR : RulesOf g R) (w : List α)
    {u : List (Symbol α g.NT)} (h : g.Derives u (w.map Symbol.terminal)) :
    GenN R (u.map toSum) w := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl =>
    have := GenN.of_terminals (R := R) w
    simpa [List.map_map, Function.comp_def, toSum] using this
  | head hp _ ih =>
    rename_i a b
    obtain ⟨r, hr, hrw⟩ := hp
    obtain ⟨p, q, rfl, rfl⟩ := ContextFreeRule.Rewrites.exists_parts hrw
    simp only [List.map_append] at ih
    obtain ⟨x, y, rfl, h1, h2⟩ := GenN.append_split ih
    obtain ⟨x1, x2, rfl, hp1, hp2⟩ := GenN.append_split h1
    have hm : (r.input, r.output.map toSum) ∈ R := (hR _ _).2 ⟨r, hr, rfl, rfl⟩
    have h3 := GenN.nonterm r.input _ hm hp2 (GenN.nil)
    have : GenN R (p.map toSum ++ [Sum.inl r.input] ++ q.map toSum) (x1 ++ (x2 ++ []) ++ y) :=
      GenN.append_of (GenN.append_of hp1 h3) h2
    simpa [toSum, List.append_assoc] using this

theorem gen_to_derives {R : List (g.NT × List (g.NT ⊕ α))} (hR : RulesOf g R) {xs : List (g.NT ⊕ α)}
    {w : List α} (h : GenN R xs w) :
    g.Derives (xs.map ofSum) (w.map Symbol.terminal) := by
  induction h with
  | nil => exact ContextFreeGrammar.Derives.refl _
  | term a _ ih =>
    simpa [ofSum] using ContextFreeGrammar.Derives.append_left ih [Symbol.terminal a]
  | @nonterm X rhs xs' u v hm h1 h2 ih1 ih2 =>
    obtain ⟨r, hr, rfl, rfl⟩ := (hR _ _).1 hm
    have ih1' : g.Derives r.output (u.map Symbol.terminal) := by
      simpa [List.map_map, Function.comp_def] using ih1
    have hprod : g.Produces (Symbol.nonterminal r.input :: xs'.map ofSum) (r.output ++ xs'.map ofSum) :=
      ⟨r, hr, ContextFreeRule.Rewrites.head _⟩
    have := (hprod.trans_derives ((ih1'.append_right _).trans (ih2.append_left _)))
    simpa [ofSum] using this


/-! Renaming nonterminals into `Fin n` -/

def renRule {n : ℕ} (ι : N → Fin n) (p : N × List (N ⊕ α)) : Fin n × List (Fin n ⊕ α) :=
  (ι p.1, p.2.map (Sum.map ι id))

theorem gen_fwd {n : ℕ} (ι : N → Fin n) {R' : List (Fin n × List (Fin n ⊕ α))}
    (hR : ∀ r ∈ R, renRule ι r ∈ R') {xs : List (N ⊕ α)} {w : List α} (h : GenN R xs w) :
    B.Gen R' (xs.map (Sum.map ι id)) w := by
  induction h with
  | nil => exact B.Gen.nil
  | term a _ ih => exact B.Gen.term a ih
  | nonterm X rhs hm _ _ ih1 ih2 =>
    exact B.Gen.nonterm (ι X) (rhs.map (Sum.map ι id)) (hR _ hm) ih1 ih2

theorem gen_back {n : ℕ} (ι : N → Fin n) (S : Set N) (hinj : S.InjOn ι)
    {R' : List (Fin n × List (Fin n ⊕ α))}
    (hR' : ∀ r' ∈ R', ∃ r ∈ R, renRule ι r = r')
    (hgood : ∀ r ∈ R, r.1 ∈ S ∧ ∀ X, Sum.inl X ∈ r.2 → X ∈ S)
    {ys : List (Fin n ⊕ α)} {w : List α} (h : B.Gen R' ys w) :
    ∀ xs : List (N ⊕ α), ys = xs.map (Sum.map ι id) → (∀ X, Sum.inl X ∈ xs → X ∈ S) →
      GenN R xs w := by
  induction h with
  | nil =>
    intro xs hx _
    cases xs with
    | nil => exact GenN.nil
    | cons x xs => simp at hx
  | term a _ ih =>
    intro xs hx hs
    cases xs with
    | nil => simp at hx
    | cons x xs =>
      rcases x with X | b
      · simp at hx
      · simp only [List.map_cons, Sum.map_inr, id, List.cons.injEq, Sum.inr.injEq] at hx
        obtain ⟨rfl, hx⟩ := hx
        exact GenN.term _ (ih xs hx (fun X hX => hs X (List.mem_cons_of_mem _ hX)))
  | nonterm X' rhs' hm _ _ ih1 ih2 =>
    intro xs hx hs
    cases xs with
    | nil => simp at hx
    | cons x xs =>
      rcases x with X | b
      · simp only [List.map_cons, Sum.map_inl, List.cons.injEq, Sum.inl.injEq] at hx
        obtain ⟨hX, hx⟩ := hx
        obtain ⟨⟨N1, rhs1⟩, hr1, hr1e⟩ := hR' _ hm
        simp only [renRule, Prod.mk.injEq] at hr1e
        obtain ⟨hN1, hrhs⟩ := hr1e
        obtain ⟨hS1, hS2⟩ := hgood _ hr1
        have hXS : X ∈ S := hs X (List.mem_cons_self ..)
        have : X = N1 := hinj hXS hS1 (by rw [← hX, hN1])
        subst this
        exact GenN.nonterm X rhs1 hr1
          (ih1 rhs1 hrhs.symm (fun Y hY => hS2 Y hY))
          (ih2 xs hx (fun Y hY => hs Y (List.mem_cons_of_mem _ hY)))
      · simp at hx


theorem gen_iff_id {n : ℕ} {R : List (Fin n × List (Fin n ⊕ α))} {ys : List (Fin n ⊕ α)} {w : List α} :
    B.Gen R ys w ↔ GenN R ys w := by
  have hren : ∀ r : Fin n × List (Fin n ⊕ α), renRule id r = r := by
    intro r; simp [renRule]
  constructor
  · intro h
    exact gen_back (R := R) id Set.univ (Set.injOn_id _) (R' := R)
      (fun r hr => ⟨r, hr, hren r⟩) (fun r _ => ⟨trivial, fun _ _ => trivial⟩) h ys (by simp)
      (fun _ _ => trivial)
  · intro h
    simpa using gen_fwd (R := R) id (R' := R) (fun r hr => by rw [hren]; exact hr) h

open Classical in
theorem cf_of_B (L : Language α) (h : B.IsCF L) : L.IsContextFree := by
  obtain ⟨n, rules, S, hL⟩ := h
  let g : ContextFreeGrammar α :=
    ⟨Fin n, S, (rules.map (fun p => (⟨p.1, p.2.map ofSum⟩ : ContextFreeRule α (Fin n)))).toFinset⟩
  have hR : RulesOf g rules := by
    intro X rhs
    simp only [g, List.mem_toFinset, List.mem_map]
    constructor
    · intro hm
      exact ⟨⟨X, rhs.map ofSum⟩, ⟨(X, rhs), hm, rfl⟩, rfl, by simp [Function.comp_def]⟩
    · rintro ⟨r, ⟨p, hp, rfl⟩, rfl, rfl⟩
      have : ((p.2.map ofSum).map toSum) = p.2 := by simp [Function.comp_def]
      simpa [this] using hp
  refine ⟨g, ?_⟩
  ext w
  rw [ContextFreeGrammar.mem_language_iff, hL, gen_iff_id]
  constructor
  · intro h
    exact derives_to_gen hR w h
  · intro h
    simpa [ofSum] using gen_to_derives hR h

open Classical in
theorem B_of_cf (L : Language α) (h : L.IsContextFree) : B.IsCF L := by
  obtain ⟨g, rfl⟩ := h
  let R : List (g.NT × List (g.NT ⊕ α)) := g.rules.toList.map (fun r => (r.input, r.output.map toSum))
  have hR : RulesOf g R := by
    intro X rhs
    simp only [R, List.mem_map, Finset.mem_toList, Prod.mk.injEq]
  let U : Finset g.NT := insert g.initial (g.rules.biUnion fun r =>
    insert r.input (r.output.filterMap (fun s => match s with
      | .nonterminal X => some X | _ => none)).toFinset)
  have hU0 : g.initial ∈ U := Finset.mem_insert_self _ _
  have hUpos : 0 < U.card := Finset.card_pos.2 ⟨_, hU0⟩
  let ι : g.NT → Fin U.card := fun x =>
    if h : x ∈ U then (U.equivFin ⟨x, h⟩) else ⟨0, hUpos⟩
  have hinj : Set.InjOn ι (U : Set g.NT) := by
    intro x hx y hy hxy
    simp only [ι, Finset.mem_coe.1 hx, Finset.mem_coe.1 hy, dite_true] at hxy
    exact congrArg Subtype.val (U.equivFin.injective hxy)
  have hgood : ∀ r ∈ R, r.1 ∈ (U : Set g.NT) ∧ ∀ X, Sum.inl X ∈ r.2 → X ∈ (U : Set g.NT) := by
    intro r' hr'
    simp only [R, List.mem_map, Finset.mem_toList] at hr'
    obtain ⟨r, hr, rfl⟩ := hr'
    refine ⟨?_, ?_⟩
    · simp only [U, Finset.mem_coe, Finset.mem_insert, Finset.mem_biUnion]
      exact Or.inr ⟨r, hr, Or.inl rfl⟩
    · intro X hX
      simp only [List.mem_map] at hX
      obtain ⟨s, hs, hsX⟩ := hX
      cases s with
      | terminal a => simp [toSum] at hsX
      | nonterminal Y =>
        simp only [toSum, Sum.inl.injEq] at hsX
        subst hsX
        simp only [U, Finset.mem_coe, Finset.mem_insert, Finset.mem_biUnion]
        refine Or.inr ⟨r, hr, Or.inr ?_⟩
        simp only [List.mem_toFinset, List.mem_filterMap]
        exact ⟨.nonterminal Y, hs, rfl⟩
  refine ⟨U.card, R.map (renRule ι), ι g.initial, fun w => ?_⟩
  rw [ContextFreeGrammar.mem_language_iff]
  constructor
  · intro h
    have h1 := derives_to_gen hR w h
    have := gen_fwd ι (R' := R.map (renRule ι)) (fun r hr => List.mem_map_of_mem hr) h1
    simpa [toSum] using this
  · intro h
    have h1 := gen_back (R := R) ι _ hinj (R' := R.map (renRule ι))
      (fun r' hr' => by simpa [List.mem_map] using hr') hgood h [Sum.inl g.initial] (by simp)
      (by intro X hX; simp at hX; subst hX; exact hU0)
    simpa [ofSum] using gen_to_derives hR h1

theorem cf_iff (L : Language α) : L.IsContextFree ↔ B.IsCF L := ⟨B_of_cf L, cf_of_B L⟩

end CF

/-! ## Assembly -/

theorem rhs_iff (α : Type) (L : Language α) :
    (∃ (T : Type) (_ : Fintype T) (R : Language (T ⊕ T)) (h : T ⊕ T → List α),
        R.IsRegular ∧ L = A.homImage h R) ↔
      ∃ (m q : ℕ) (s : Fin q) (δ : Fin q → (Fin m ⊕ Fin m) → Fin q) (acc : Finset (Fin q))
        (h : Fin m ⊕ Fin m → List α),
        ∀ w : List α, w ∈ L ↔ ∃ u : List (Fin m ⊕ Fin m),
          B.IsDyck u ∧ B.DFAAccepts s δ acc u ∧ u.flatMap h = w := by
  constructor
  · rintro ⟨T, hT, R, h, hreg, hL⟩
    let e : T ≃ Fin (Fintype.card T) := Fintype.equivFin T
    obtain ⟨q, s, δ, acc, hR⟩ := (regular_iff e R).1 hreg
    have hrt : ∀ x : T ⊕ T, Sum.map e.symm e.symm (Sum.map e e x) = x := by
      intro x; cases x <;> simp
    have hrt' : ∀ x : Fin (Fintype.card T) ⊕ Fin (Fintype.card T),
        Sum.map e e (Sum.map e.symm e.symm x) = x := by
      intro x; cases x <;> simp
    refine ⟨Fintype.card T, q, s, δ, acc, fun x => h (Sum.map e.symm e.symm x), fun w => ?_⟩
    rw [hL]
    constructor
    · rintro ⟨w', hd, hr, rfl⟩
      refine ⟨w'.map (Sum.map e e), (isDyck_iff e w').1 hd, (hR w').1 hr, ?_⟩
      rw [List.flatMap_map]
      congr 1
      funext x
      simp [hrt]
    · rintro ⟨u, hd, hr, rfl⟩
      refine ⟨u.map (Sum.map e.symm e.symm), ?_, ?_, ?_⟩
      · show A.IsDyck T _
        rw [isDyck_iff e]
        simpa [List.map_map, Function.comp_def, hrt'] using hd
      · rw [hR]
        simpa [List.map_map, Function.comp_def, hrt'] using hr
      · rw [List.flatMap_map]
  · rintro ⟨m, q, s, δ, acc, h, hw⟩
    let R : Language (Fin m ⊕ Fin m) := {u | B.DFAAccepts s δ acc u}
    have hreg : R.IsRegular := by
      rw [regular_iff (Equiv.refl (Fin m))]
      exact ⟨q, s, δ, acc, fun u => by simp [R]; exact Iff.rfl⟩
    refine ⟨Fin m, inferInstance, R, h, hreg, ?_⟩
    ext w
    rw [hw]
    constructor
    · rintro ⟨u, hd, hr, rfl⟩
      exact ⟨u, isDyck_to_A hd, hr, rfl⟩
    · rintro ⟨u, hd, hr, rfl⟩
      exact ⟨u, isDyck_of_A hd, hr, rfl⟩

/-- **A ↔ B.** Each direction takes the other statement as hypothesis: grammars, Dyck languages,
DFAs and homomorphisms of the two versions are matched one for one. -/
theorem equiv : A.Statement ↔ B.Statement := by
  constructor
  · intro hA α _ L
    exact (cf_iff L).symm.trans ((hA α L).trans (rhs_iff α L))
  · intro hB α _ L
    exact (cf_iff L).trans ((hB α L).trans (rhs_iff α L).symm)

end TuriMath.ChomskySchutzenberger
