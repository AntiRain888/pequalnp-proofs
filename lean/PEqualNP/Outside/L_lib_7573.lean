import PEqualNP.Defs
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace OpenGoat7573

private def bit {K : Type} [Field K] (x : Bool) : K := if x then 1 else 0

private def block {K : Type} [Field K] (p q r : Bool) (x y : Bool) : K :=
  match x, y with
  | false, false => 1
  | false, true  => bit p
  | true, false  => bit q
  | true, true   => bit r

private def inverse {K : Type} [Field K] (p q r : Bool) (x y : Bool) : K :=
  (if r then (1 : K) else -1) *
  match x, y with
  | false, false => bit r
  | false, true  => -bit p
  | true, false  => -bit q
  | true, true   => 1

private theorem coefficient {K : Type} [Field K] (p q r : Bool) (h : r ≠ (p && q))
    (x z : Bool) :
    (∑ y : Bool, (block p q r x y : K) * inverse p q r y z) =
      if x = z then 1 else 0 := by
  cases p <;> cases q <;> cases r <;> cases x <;> cases z <;>
    simp_all [block, inverse, bit]

private theorem colors : ∀ (a b u v : Fin 3), a ≠ b → u ≠ a → v ≠ b →
    decide (u ≠ v) ≠ (decide (a ≠ v) && decide (u ≠ b)) := by decide

private theorem indicator {K : Type} [Field K] {s : ℕ} (p : Fin s → Prop)
    [DecidablePred p] :
    (∏ i, if p i then (1 : K) else 0) = if ∀ i, p i then 1 else 0 := by
  classical
  by_cases h : ∀ i, p i
  · simp [h]
  · obtain ⟨i, hi⟩ := not_forall.mp h
    rw [ite_eq_right h]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)

private theorem entry {K : Type} [Field K] (a b u v : Fin 3) (hab : a ≠ b)
    (x y : Bool) :
    (if (if x then u else a) ≠ (if y then v else b) then (1 : K) else 0) =
    block (decide (a ≠ v)) (decide (u ≠ b)) (decide (u ≠ v)) x y := by
  cases x <;> cases y <;> simp [block, bit, hab]

end OpenGoat7573

theorem PEqualNP.Outside.L_lib_7573 :
    ∀ {K : Type} [Field K] (s : ℕ) (a b u1 v1 : Fin s → Fin 3),
    (∀ i : Fin s, a i ≠ b i) →
    (∀ i : Fin s, u1 i ≠ a i) →
    (∀ i : Fin s, v1 i ≠ b i) →
    (Matrix.of fun (x y : Fin s → Bool) =>
      if ∀ i : Fin s, (if x i then u1 i else a i) ≠ (if y i then v1 i else b i)
      then (1 : K) else 0).rank = 2 ^ s := by
  classical
  intro K _ s a b u v hab hua hvb
  let p := fun i => decide (a i ≠ v i)
  let q := fun i => decide (u i ≠ b i)
  let r := fun i => decide (u i ≠ v i)
  let A : Matrix (Fin s → Bool) (Fin s → Bool) K :=
    Matrix.of fun x y => ∏ i, OpenGoat7573.block (p i) (q i) (r i) (x i) (y i)
  let B : Matrix (Fin s → Bool) (Fin s → Bool) K :=
    Matrix.of fun x y => ∏ i, OpenGoat7573.inverse (p i) (q i) (r i) (x i) (y i)
  have hA :
      (Matrix.of fun (x y : Fin s → Bool) =>
        if ∀ i, (if x i then u i else a i) ≠ (if y i then v i else b i)
        then (1 : K) else 0) = A := by
    ext x y
    simp only [A, Matrix.of_apply]
    rw [← OpenGoat7573.indicator]
    exact Finset.prod_congr rfl fun i _ =>
      OpenGoat7573.entry (a i) (b i) (u i) (v i) (hab i) (x i) (y i)
  have hAB : A * B = 1 := by
    ext x z
    rw [Matrix.mul_apply]
    simp only [A, B, Matrix.of_apply]
    simp only [← Finset.prod_mul_distrib]
    rw [← Fintype.prod_sum (κ := fun _ : Fin s => Bool) (fun (i : Fin s) (j : Bool) =>
      (OpenGoat7573.block (p i) (q i) (r i) (x i) j : K) *
      OpenGoat7573.inverse (p i) (q i) (r i) j (z i))]
    calc
      _ = ∏ i : Fin s, (if x i = z i then (1 : K) else 0) := by
        apply Finset.prod_congr rfl
        intro i _
        exact OpenGoat7573.coefficient (p i) (q i) (r i)
          (OpenGoat7573.colors _ _ _ _ (hab i) (hua i) (hvb i)) (x i) (z i)
      _ = _ := by
        rw [OpenGoat7573.indicator]
        simp only [Matrix.one_apply, funext_iff]
  rw [hA]
  have hr := Matrix.rank_mul_le_left A B
  rw [hAB, Matrix.rank_one] at hr
  simpa using le_antisymm (Matrix.rank_le_card_width A) hr

