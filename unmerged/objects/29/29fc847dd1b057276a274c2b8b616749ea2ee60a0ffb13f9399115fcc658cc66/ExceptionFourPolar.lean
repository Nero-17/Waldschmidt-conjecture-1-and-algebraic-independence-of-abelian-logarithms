import Q484.Crystal.ExceptionFourEvenFinite
namespace Q484.Crystal
open Finset
noncomputable section
variable {K R : Type} [Field K] [CommRing R] [Algebra K R]

def fourPolarWord (p q : Fin 4 → K × K) (i : Fin 5)
    (z : Fin 4 → Fin 2 → R) : R :=
  let w := exceptionFourChoices p q i
  exceptionFourLinear (z 0 0) (z 0 1) w.1 * exceptionFourLinear (z 1 0) (z 1 1) w.2.1 *
    exceptionFourLinear (z 2 0) (z 2 1) w.2.2.1 * exceptionFourLinear (z 3 0) (z 3 1) w.2.2.2

def fourPolarRead (p q : Fin 4 → K × K) (r : Fin 5 → K)
    (z : Fin 4 → Fin 2 → R) : R := ∑ i, r i • fourPolarWord p q i z

theorem fourPolarLift (p q : Fin 4 → K × K) (u : Fin 2 → R) (w : R)
    (hw : w ∈ Submodule.span K (Set.range (exceptionFourProducts (u 0) (u 1) p q))) :
    ∃ r : Fin 5 → K, fourPolarRead p q r (fun _ => u) = w := by
  induction hw using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨i,rfl⟩ := hz
    refine ⟨fun l => if i = l then 1 else 0, ?_⟩
    simp [fourPolarRead, ite_smul, fourPolarWord, exceptionFourProducts]
  | zero => exact ⟨fun _ => 0, by simp [fourPolarRead]⟩
  | add x y _ _ hx hy =>
    obtain ⟨a,rfl⟩ := hx
    obtain ⟨b,rfl⟩ := hy
    exact ⟨fun i => a i + b i, by simp [fourPolarRead, add_smul, sum_add_distrib]⟩
  | smul c x _ hx =>
    obtain ⟨a,rfl⟩ := hx
    exact ⟨fun i => c * a i, by simp [fourPolarRead, mul_smul, Finset.smul_sum]⟩

def fourPolarBlock (p q : Fin 4 → K × K) (r s : Fin 5 → K) (a b : R)
    (z : Fin 4 → Fin 2 → R) : R :=
  a * fourPolarRead p q r z + b * fourPolarRead p q s z

theorem fourPolarPair (p q : Fin 4 → K × K)
    (h : (exceptionFourMatrix p q).det ≠ 0) (u : Fin 2 → R) (C : R)
    (hc : C ∈ Submodule.span K {z : R | ∃ a b : ℕ, a+b=3 ∧ u 0^a*u 1^b=z}) :
    ∃ r s : Fin 5 → K, ∀ a b : R,
      fourPolarBlock p q r s a b (fun _ => u) = C * (a * u 0 + b * u 1) := by
  obtain ⟨cx,cy⟩ := exceptionFourCubicPair (u 0) (u 1) p q h C hc
  obtain ⟨r,hr⟩ := fourPolarLift p q u _ cx
  obtain ⟨s,hs⟩ := fourPolarLift p q u _ cy
  refine ⟨r,s,fun a b => ?_⟩
  rw [fourPolarBlock,hr,hs]
  ring

/-- Every actual four-slot readout has a coordinate tensor, off diagonal too. -/
theorem fourPolarWordTensor (p q : Fin 4 → K × K) (i : Fin 5) :
    ∃ A : (Fin 4 → Fin 2) → R, ∀ z : Fin 4 → Fin 2 → R,
      (∑ x, A x * ∏ j, z j (x j)) = fourPolarWord p q i z := by
  let w := exceptionFourChoices p q i
  let r : Fin 4 → K × K := ![w.1,w.2.1,w.2.2.1,w.2.2.2]
  let l : Fin 4 → Fin 2 → R := fun j => ![algebraMap K R (r j).1,algebraMap K R (r j).2]
  refine ⟨fun x => ∏ j, l j (x j), fun z => ?_⟩
  simp_rw [← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun j k => l j k * z j k)]
  simp [Fin.prod_univ_succ, Fin.sum_univ_two, l, r, w, fourPolarWord,
    exceptionFourLinear, Algebra.smul_def, mul_assoc]

#print axioms fourPolarPair
#print axioms fourPolarWordTensor
end
end Q484.Crystal
