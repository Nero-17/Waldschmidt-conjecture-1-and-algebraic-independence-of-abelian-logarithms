import N50_Data
import Q484.Spectral.LatticeMesh
import Q484.Spectral.LatticeCellProduct
namespace Q484.Spectral
open scoped Classical
noncomputable section
variable {r R : ℕ} {J : Type} [Fintype J] (P : J → FixedPorts r R)

def n50Projection (x : Fin r → ℝ × ℝ) : (Fin r → ℝ) →ₗ[ℝ] (ℝ × ℝ) :=
  ∑ i, (LinearMap.proj i : (Fin r → ℝ) →ₗ[ℝ] ℝ).smulRight (x i)

theorem n50_basis (x : Fin r → ℝ × ℝ) (i : Fin r) :
    n50Projection x (Pi.single i 1) = x i := by
  simp [n50Projection,LinearMap.sum_apply,Pi.single_apply,ite_smul]

theorem n50_leg (x : Fin r → ℝ × ℝ) (o : Fin r → Fin R) (i : Fin r) :
    latticePhysical P x (∑ j, x j) (latticeLocation P o i) =
      (R : ℝ)⁻¹ • n50Projection x
        ((fun j => ((o j).val : ℝ) + 1) + Pi.single i 1) := by
  change (R : ℝ)⁻¹ • latticePoint x (∑ j, x j) (checkAt i o) = _
  rw [latticePoint_checkAt,map_add,n50_basis]
  simp [latticePoint,n50Projection,LinearMap.sum_apply,add_smul,
    Finset.sum_add_distrib,add_comm,Nat.cast_smul_eq_nsmul]

abbrev N50Check := Σ a : J, Fin (R^3) × ↥(reachedChecks R (P a).sites)

theorem n50_check_labels : Function.Injective
    (fun z : N50Check P => (z.1,z.2.1,z.2.2.val)) := by
  rintro ⟨a,k,y⟩ ⟨b,l,z⟩ h
  have hab : a = b := (Prod.mk.inj h).1
  subst b
  have hkl : k = l := (Prod.mk.inj (Prod.mk.inj h).2).1
  subst l
  have hyz : y = z := Subtype.ext (Prod.mk.inj (Prod.mk.inj h).2).2
  subst z
  rfl

theorem n50_missing (a : J) (i : ↥(P a).sites)
    (y : ↥(reachedChecks R (P a).sites)) :
    y.val ∈ freeChecks R (P a).sites i.val ↔
      ¬ ∃ o : Fin r → Fin R, checkAt i.val o = y.val := by
  simp [freeChecks,suppliedChecks,y.property]

theorem n50_unique_source (i : Fin r) :
    Function.Injective (checkAt i (R := R)) := by
  intro a b h
  funext j
  exact Fin.ext (Nat.add_right_cancel (congrFun h j))

theorem n50_free_leg (a : J) (k : Fin (R^3)) (i : ↥(P a).sites)
    (y : ↥(freeChecks R (P a).sites i.val))
    (v : ZMod (P a).m) :
    ∃ u : ∀ z, latticeBoundaryAlphabet P z,
      u (latticeFreeLocation P a i y) a k i y.property = v := by
  let u : ∀ z, latticeBoundaryAlphabet P z := fun _ b _ _ _ =>
    if h : a = b then cast (congrArg (fun j => ZMod (P j).m) h) v else 0
  exact ⟨u,by simp [u]⟩

theorem n50_counts (r R : ℕ) (hR : 0 < R) :
    Fintype.card (LatticeCell r R) = R^(r+3) ∧
    Fintype.card (LatticeCell r R) / R = R^(r+2) := by
  have h : Fintype.card (LatticeCell r R) = R^(r+3) := by
    simp [LatticeCell,pow_add,mul_comm]
  refine ⟨h,?_⟩
  rw [h,show r+3 = (r+2)+1 by omega,pow_succ,Nat.mul_div_cancel _ hR]
end
end Q484.Spectral
