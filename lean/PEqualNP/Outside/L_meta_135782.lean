import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_135782_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

private def Ord (u v : List Bool) : Prop :=
  u.length = v.length ∧ ∀ k, u.getD k false = true → v.getD k false = true

private def step (v : List Bool) (g : Gate) :=
  v ++ [g.op.eval (g.inputs.map fun i => v.getD i false)]

private theorem orderedInput {n} {x y : Fin n → Bool} (h : x ≤ y) :
    Ord (List.ofFn x) (List.ofFn y) := by
  refine ⟨by simp, ?_⟩
  intro k hx
  by_cases hk : k < n
  · rw [List.getD_eq_getElem _ _ (by simpa using hk)] at hx
    rw [List.getD_eq_getElem _ _ (by simpa using hk)]
    simp only [List.getElem_ofFn] at hx ⊢
    have order := h ⟨k,hk⟩
    rw [hx] at order
    exact le_antisymm (by cases y ⟨k,hk⟩ <;> decide) order
  · rw [List.getD_eq_default _ _ (by simp; omega)] at hx
    contradiction

private theorem appended {u v : List Bool} (ordered : Ord u v) {a b : Bool}
    (last : a = true → b = true) : Ord (u ++ [a]) (v ++ [b]) := by
  obtain ⟨len,h⟩ := ordered
  refine ⟨by simp [len], ?_⟩
  intro k
  by_cases hk : k < u.length
  · rw [List.getD_append _ _ _ _ hk, List.getD_append _ _ _ _ (len ▸ hk)]
    exact h k
  · rw [List.getD_append_right _ _ _ _ (by omega),
        List.getD_append_right _ _ _ _ (by omega), ←len]
    cases k-u.length <;> simp_all

private theorem posStep (g : Gate) (hg : g.op = .and ∨ g.op = .or)
    {u v : List Bool} (h : Ord u v) : Ord (step u g) (step v g) := by
  apply appended h
  rcases hg with hg|hg
  · simp only [hg,GateOp.eval,List.all_eq_true,List.mem_map,forall_exists_index,and_imp]
    intro hu _ i hi eq
    subst_vars
    exact h.2 i (hu _ _ hi rfl)
  · simp only [hg,GateOp.eval,List.any_eq_true,List.mem_map]
    rintro ⟨_,⟨i,hi,rfl⟩,yes⟩
    exact ⟨_,⟨i,hi,rfl⟩,h.2 i yes⟩

private theorem negAnti (g : Gate) (hg : g.op = .not) {u v : List Bool} (h : Ord u v) :
    g.op.eval (g.inputs.map fun i => v.getD i false) = true →
      g.op.eval (g.inputs.map fun i => u.getD i false) = true := by
  cases he : g.inputs with
  | nil => simp [hg,GateOp.eval]
  | cons i more =>
    simp only [hg,GateOp.eval,List.map_cons,List.headD_cons,Bool.not_eq_true']
    intro hv
    cases hu : u.getD i false
    · rfl
    · have := h.2 i hu
      simp_all

private def good (gs : List Gate) : Prop :=
  ∀ g ∈ gs, g.op = .and ∨ g.op = .or ∨ g.op = .not
private def cnt (gs : List Gate) := PEqualNP.NotBracket.notCount ⟨gs,0⟩

private theorem positiveRun (gs : List Gate) (ops : good gs) (hn : cnt gs = 0)
    {u v : List Bool} (ord : Ord u v) : Ord (gs.foldl step u) (gs.foldl step v) := by
  induction gs generalizing u v with
  | nil => exact ord
  | cons g rest ih =>
    have hh := ops g (by simp)
    have hr : good rest := fun x hx => ops x (by simp [hx])
    by_cases ng : g.op = .not
    · simp [cnt,PEqualNP.NotBracket.notCount,ng] at hn
    · apply ih hr (by simpa [cnt,PEqualNP.NotBracket.notCount,ng] using hn)
      exact posStep g (by tauto) ord

private theorem oneRun (gs : List Gate) (ops : good gs) (hn : cnt gs ≤ 1)
    {u v w z : List Bool} (h₁ : Ord u v) (h₂ : Ord v w) (h₃ : Ord w z) :
    Ord (gs.foldl step u) (gs.foldl step v) ∨ Ord (gs.foldl step w) (gs.foldl step z) := by
  induction gs generalizing u v w z with
  | nil => exact Or.inl h₁
  | cons g rest ih =>
    have hh := ops g (by simp)
    have hr : good rest := fun x hx => ops x (by simp [hx])
    by_cases ng : g.op = .not
    · have zero : cnt rest = 0 := by simpa [cnt,PEqualNP.NotBracket.notCount,ng] using hn
      let val (l : List Bool) := g.op.eval (g.inputs.map fun i => l.getD i false)
      by_cases keep : val u = true → val v = true
      · exact Or.inl (positiveRun rest hr zero (appended h₁ keep))
      · have vf : val v = false := by cases h : val v <;> simp_all
        have wf : val w ≠ true := fun y => by
          have := negAnti g ng h₂ y
          change val v = true at this
          simp_all
        exact Or.inr (positiveRun rest hr zero (appended h₃ (fun yes => (wf yes).elim)))
    · have pn : g.op = .and ∨ g.op = .or := by tauto
      exact ih hr (by simpa [cnt,PEqualNP.NotBracket.notCount,ng] using hn)
        (posStep g pn h₁) (posStep g pn h₂) (posStep g pn h₃)

/-- Along an increasing input chain, a single NOT cannot account for two
separate true-to-false transitions. The circuit reads the original input wires. -/
theorem two_drops {n : Nat} (C : Circuit) (fan : FanInTwo C)
    (a b c d : Fin n → Bool) (ab : a ≤ b) (bc : b ≤ c) (cd : c ≤ d)
    (ha : C.eval (List.ofFn a) = true) (hb : C.eval (List.ofFn b) = false)
    (hc : C.eval (List.ofFn c) = true) (hd : C.eval (List.ofFn d) = false) :
    2 ≤ PEqualNP.NotBracket.notCount C := by
  by_contra! h
  have low : cnt C.gates ≤ 1 := by
    change cnt C.gates < 2 at h
    omega
  have ops : good C.gates := fun g hg => (fan g hg).1
  rcases oneRun C.gates ops low (orderedInput ab) (orderedInput bc) (orderedInput cd) with l|r
  · have bad := l.2 C.output ha
    change C.eval (List.ofFn b) = true at bad
    simp_all
  · have bad := r.2 C.output hc
    change C.eval (List.ofFn d) = true at bad
    simp_all

end PEqualNP.Outside.L_meta_135782_aux

-- The chain argument is the one-NOT case of Markov's inversion bound.
theorem PEqualNP.Outside.L_meta_135782 :
    ∀ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C →
      (∀ x : Fin 6 → Bool, C.eval (List.ofFn x) =
        (12315834138077725125 : Nat).testBit (PEqualNP.MetaComplexity.tableIndex x)) →
      2 ≤ PEqualNP.NotBracket.notCount C := by
  intro C fan eval
  let bits (m : Nat) (i : Fin 6) : Bool := m.testBit i.val
  apply PEqualNP.Outside.L_meta_135782_aux.two_drops C fan (bits 0) (bits 4) (bits 6) (bits 14)
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals rw [eval]; decide +kernel

