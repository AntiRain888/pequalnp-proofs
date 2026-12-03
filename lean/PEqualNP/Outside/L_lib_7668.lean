set_option synthInstance.maxSize 8192 in
theorem PEqualNP.Outside.L_lib_7668 :
  let fits := fun (keep : Bool) (a b : Fin 3) => ∃ x2 x3 x4 x5 : Fin 3, (3 : Nat).testBit b.val = true ∧ (5 : Nat).testBit x3.val = true ∧ (6 : Nat).testBit x4.val = true ∧ (6 : Nat).testBit x5.val = true ∧ a ≠ x4 ∧ b ≠ x2 ∧ b ≠ x5 ∧ x2 ≠ x3 ∧ x2 ≠ x5 ∧ (keep = false ∨ x3 ≠ x4); ∀ a b : Fin 3, (fits true a b ↔ (203 : Nat).testBit (3 * a.val + b.val) = true) ∧ ((fits false a b ∧ ¬ fits true a b) ↔ (16 : Nat).testBit (3 * a.val + b.val) = true) := by
  dsimp only
  letI allThree (p : Fin 3 → Prop) [DecidablePred p] : Decidable (∀ i, p i) :=
    decidable_of_iff (p 0 ∧ p 1 ∧ p 2) (by simp only [Fin.forall_fin_succ, Fin.forall_fin_zero, and_true] <;> rfl)
  letI anyThree (p : Fin 3 → Prop) [DecidablePred p] : Decidable (∃ i, p i) :=
    decidable_of_iff (p 0 ∨ p 1 ∨ p 2) (by simp only [Fin.exists_fin_succ, Fin.exists_fin_zero, or_false] <;> rfl)
  exact of_decide_eq_true rfl
