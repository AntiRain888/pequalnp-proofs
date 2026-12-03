set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
set_option synthInstance.maxSize 8192 in
theorem PEqualNP.Outside.L_lib_8063 :
  let left := fun (a b c : Nat) => ((List.range 3).filter (fun k => (a != ((k / 1) % 3)) && (b != ((k / 1) % 3)) && (c != ((k / 1) % 3)))).length; let right := fun (a b c : Nat) => ((List.range 9).filter (fun k => (5 : Nat).testBit c && (3 : Nat).testBit ((k / 3) % 3) && (a != ((k / 1) % 3)) && (b != ((k / 3) % 3)) && (c != ((k / 1) % 3)) && (((k / 1) % 3) != ((k / 3) % 3)))).length; let ways := fun (a : Nat) => ((List.range 9).map (fun t => let b := t / 3; let c := t % 3; left a b c * right a b c)).sum; ∀ a : Fin 3, ways a.val = ([8,3,7] : List Nat).getD a.val 0 := by
  dsimp only
  letI allThree (p : Fin 3 → Prop) [DecidablePred p] : Decidable (∀ i, p i) :=
    decidable_of_iff (p 0 ∧ p 1 ∧ p 2) (by simp only [Fin.forall_fin_succ, Fin.forall_fin_zero, and_true] <;> rfl)
  exact of_decide_eq_true rfl
