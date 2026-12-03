import PEqualNP.Defs
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.LinearCombination

namespace PEqualNP.Outside.L_lib_7558_aux

section Coefficients

variable {R ι : Type*} [CommRing R] [Fintype ι]

def cubicIdeal (u w : ι → R) : Ideal R := by
  refine ⟨⟨⟨{x | ∃ A B : ι → R, x = ∑ i, (A i * (w i ^ 3 - w i) + B i * (u i ^ 3 - u i))}, ?_⟩, ?_⟩, ?_⟩
  · rintro x y ⟨A, B, rfl⟩ ⟨C, D, rfl⟩
    refine ⟨fun i => A i + C i, fun i => B i + D i, ?_⟩
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  · exact ⟨fun _ => 0, fun _ => 0, by simp⟩
  · rintro a x ⟨A, B, rfl⟩
    refine ⟨fun i => a * A i, fun i => a * B i, ?_⟩
    change a * (∑ i, (A i * (w i ^ 3 - w i) + B i * (u i ^ 3 - u i))) = _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring

theorem quotient_cube_w (u w : ι → R) (i : ι) :
    (Ideal.Quotient.mk (cubicIdeal u w) (w i)) ^ 3 = Ideal.Quotient.mk (cubicIdeal u w) (w i) := by
  classical
  have hm : w i ^ 3 - w i ∈ cubicIdeal u w := by
    refine ⟨fun j => if j = i then 1 else 0, fun _ => 0, ?_⟩
    simp [ite_mul]
  have h := Ideal.Quotient.eq_zero_iff_mem.mpr hm
  simpa only [map_sub, map_pow, sub_eq_zero] using h

theorem quotient_cube_u (u w : ι → R) (i : ι) :
    (Ideal.Quotient.mk (cubicIdeal u w) (u i)) ^ 3 = Ideal.Quotient.mk (cubicIdeal u w) (u i) := by
  classical
  have hm : u i ^ 3 - u i ∈ cubicIdeal u w := by
    refine ⟨fun _ => 0, fun j => if j = i then 1 else 0, ?_⟩
    simp [ite_mul]
  have h := Ideal.Quotient.eq_zero_iff_mem.mpr hm
  simpa only [map_sub, map_pow, sub_eq_zero] using h

theorem coefficients_of_quotient_zero (u w : ι → R) (x : R)
    (h : Ideal.Quotient.mk (cubicIdeal u w) x = 0) :
    ∃ A B : ι → R, x = ∑ i, (A i * (w i ^ 3 - w i) + B i * (u i ^ 3 - u i)) :=
  Ideal.Quotient.eq_zero_iff_mem.mp h

end Coefficients

open scoped BigOperators


theorem oddCycle_product_zero {R : Type*} [CommRing R] (k : ℕ)
    (t : Fin (2 * k + 3) → R) (v : R)
    (h : ∀ i, v * (t i ^ 2 - 1) = 0) :
    v * (∏ i : Fin (2 * k + 3), (t i - t (i + 1))) = 0 := by
  classical
  let n := 2 * k + 2
  let d : Fin n → R := fun i => t i.castSucc - t i.succ
  let E := ∏ i : Fin n, d i
  let Q := v * E
  have hstep (a : ℕ) (ha : a < n) :
      Q * t ⟨a, by omega⟩ = -(Q * t ⟨a + 1, by omega⟩) := by
    let i : Fin n := ⟨a, ha⟩
    change Q * t i.castSucc = -(Q * t i.succ)
    let rest := ∏ j ∈ (Finset.univ.erase i), d j
    have split : E = rest * d i :=
      (Finset.prod_erase_mul Finset.univ d (Finset.mem_univ i)).symm
    have pair : Q * t i.castSucc + Q * t i.succ = 0 := by
      calc
        _ = rest * (v * (t i.castSucc ^ 2 - 1) - v * (t i.succ ^ 2 - 1)) := by
          dsimp only [Q]
          rw [split]
          dsimp only [d]
          ring
        _ = 0 := by rw [h, h]; ring
    linear_combination pair
  have hwalk (j : ℕ) : ∀ hj : 2 * j ≤ n,
      Q * t ⟨2 * j, by omega⟩ = Q * t 0 := by
    induction j with
    | zero => intro; rfl
    | succ j ih =>
      intro hj
      have a := hstep (2 * j) (by omega)
      have b := hstep (2 * j + 1) (by omega)
      rw [b, neg_neg] at a
      have ix : (⟨2 * (j + 1), by omega⟩ : Fin (n + 1)) =
          ⟨2 * j + 1 + 1, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [ix]
      exact a.symm.trans (ih (by omega))
  have bound : 2 * (k + 1) ≤ n := by dsimp [n]; omega
  have ix : (Fin.last n : Fin (n + 1)) =
      ⟨2 * (k + 1), by omega⟩ := Fin.ext (by dsimp [n]; omega)
  have last : Q * t (Fin.last n) = Q * t 0 := by
    rw [ix]
    exact hwalk (k + 1) bound
  change v * (∏ i : Fin (n + 1), (t i - t (i + 1))) = 0
  rw [Fin.prod_univ_castSucc]
  simp only [Fin.last_add_one, Fin.coeSucc_eq_succ]
  change v * (E * (t (Fin.last n) - t 0)) = 0
  calc
    _ = Q * t (Fin.last n) - Q * t 0 := by dsimp only [Q]; ring
    _ = 0 := sub_eq_zero.mpr last

theorem edge_reduction {R : Type} [CommRing R] (a b c d : R)
    (ha : a^3=a) (hb : b^3=b) :
    (a-b)*(c-b)*(a-d) =
      (a*c+b*d-a*b-c*d*a^2*b^2)*((a+(1-a^2)*c)-(b+(1-b^2)*d)) := by
  have h :
      (a-b)*(c-b)*(a-d) =
      (a*c+b*d-a*b-c*d*a^2*b^2)*((a+(1-a^2)*c)-(b+(1-b^2)*d)) +
        c*(c-b+b^2*d*(1-a*c))*(a^3-a) -
        d*(d-a+a^2*c*(1-b*d))*(b^3-b) := by ring
  simpa only [ha,hb,sub_self,mul_zero,add_zero,sub_zero] using h

theorem shadow_square {R : Type} [CommRing R] (u w : R)
    (hu : u^3=u) (hw : w^3=w) :
    u * ((w+(1-w^2)*u)^2-1) = 0 := by
  calc
    u * ((w+(1-w^2)*u)^2-1) =
        (1-w^2)^2*(u^3-u) + u*(w-2*u)*(w^3-w) := by ring
    _ = 0 := by rw [hu,hw]; ring

theorem reduced_product {R : Type} [CommRing R] (k : ℕ)
    (u w : Fin (2*k+3) → R) (hu : ∀ i,(u i)^3=u i) (hw : ∀ i,(w i)^3=w i)
    (odd : ∀ (v : R) (t : Fin (2*k+3) → R), (∀ i, v*((t i)^2-1)=0) →
      v * (∏ i, (t i-t (i+1))) = 0) :
    (∏ i, u i*(w i-w (i+1))*(u i-w (i+1))*(w i-u (i+1))) = 0 := by
  classical
  let t := fun i => w i+(1-(w i)^2)*u i
  let q := fun i => w i*u i+w (i+1)*u (i+1)-w i*w (i+1)-
    u i*u (i+1)*(w i)^2*(w (i+1))^2
  let v := ∏ i, u i
  have hs (i : Fin (2*k+3)) : v*((t i)^2-1)=0 := by
    have hv : u i * (∏ j ∈ Finset.univ.erase i, u j) = v :=
      Finset.mul_prod_erase _ _ (Finset.mem_univ i)
    calc
      v*((t i)^2-1) = (∏ j ∈ Finset.univ.erase i, u j)*(u i*((t i)^2-1)) := by
        rw [← hv]; ring
      _ = 0 := by rw [shadow_square _ _ (hu i) (hw i),mul_zero]
  have ho := odd v t hs
  calc
    (∏ i, u i*(w i-w (i+1))*(u i-w (i+1))*(w i-u (i+1))) =
        ∏ i, ((u i*q i)*(t i-t (i+1))) := by
      apply Finset.prod_congr rfl
      intro i _
      have he := edge_reduction (w i) (w (i+1)) (u i) (u (i+1)) (hw i) (hw (i+1))
      calc
        _ = u i*((w i-w (i+1))*(u i-w (i+1))*(w i-u (i+1))) := by ring
        _ = (u i*q i)*(t i-t (i+1)) := by rw [he]; dsimp [q,t]; ring
    _ = ((∏ i, u i)*(∏ i, q i))*(∏ i, (t i-t (i+1))) := by
      simp only [Finset.prod_mul_distrib]
    _ = (∏ i, q i)*(v*(∏ i, (t i-t (i+1)))) := by dsimp [v]; ring
    _ = 0 := by rw [ho,mul_zero]

end PEqualNP.Outside.L_lib_7558_aux

open PEqualNP.Outside.L_lib_7558_aux in
theorem PEqualNP.Outside.L_lib_7558 : (∀ {R : Type} [CommRing R] (k : ℕ) (u w : Fin (2 * k + 3) → R),
  ∃ (A B : Fin (2 * k + 3) → R),
    Finset.univ.prod (fun i : Fin (2 * k + 3) =>
      u i * (w i - w (i + 1)) * (u i - w (i + 1)) * (w i - u (i + 1))) =
    Finset.univ.sum (fun i : Fin (2 * k + 3) =>
      A i * (w i ^ 3 - w i) + B i * (u i ^ 3 - u i))) := by
  intro R _ k u w
  let q := Ideal.Quotient.mk (cubicIdeal u w)
  apply coefficients_of_quotient_zero u w
  change q (∏ i, (u i * (w i - w (i + 1)) * (u i - w (i + 1)) * (w i - u (i + 1)))) = 0
  simp only [map_prod, map_mul, map_sub]
  exact reduced_product k (fun i => q (u i)) (fun i => q (w i))
    (quotient_cube_u u w) (quotient_cube_w u w)
    (fun v t h => oddCycle_product_zero k t v h)
