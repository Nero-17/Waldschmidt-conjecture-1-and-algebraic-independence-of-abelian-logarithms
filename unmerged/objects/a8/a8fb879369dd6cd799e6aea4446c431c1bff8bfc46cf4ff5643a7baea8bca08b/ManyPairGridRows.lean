import Q484.JointCrystal.ManyPairForms
import Q484.FourierCut.FamilyMap
open Q484.FourierCut
namespace Q484.JointCrystal
open Q484.CrystalFull Q484.Height Q484.Height.MarkedProjection Matrix
noncomputable section
set_option maxHeartbeats 2300000
variable {ι : Type} [Fintype ι] [DecidableEq ι] {d : ℕ}
  (h : Fin d ≃ Letter ι) (A : Q484.CrystalFull.Frame ℂ) (U : ι → Q484.CrystalFull.Frame ℂ)
local notation "τ" => (2*Real.pi*Complex.I : ℂ)

variable {N : ℕ} [NeZero N]
theorem manyPairGridRow (r : Fin 2) (f : Option ι × Fin 2 → ℤ × ℤ →+ ℂ)
    (hf : ∀ (i : Option ι × Fin 2) (b : Fin 2), τ * (i.1.elim A U)⁻¹ r b =
      f i (if b = 0 then (1,0) else (0,1)))
    (y : Fin d → ZMod N) (i : Option ι × Fin 2) :
    manyPairRow h A U i r (fun j => (gridPoint (torsionEquiv d N y) j : ℂ)) =
    f i ((y (h.symm (i.1,0,i.2))).val,(y (h.symm (i.1,1,i.2))).val) / (N : ℂ) := by
  have he (a b : ℕ) : f i ((a:ℤ),(b:ℤ)) = (a:ℂ) * f i (1,0) + (b:ℂ) * f i (0,1) := by
    have eq : ((a:ℤ),(b:ℤ)) = a • ((1,0) : ℤ × ℤ) + b • ((0,1) : ℤ × ℤ) := by
      ext <;> simp [nsmul_eq_mul]
    rw [eq,map_add,map_nsmul,map_nsmul,nsmul_eq_mul,nsmul_eq_mul]
  simp only [manyPairRow,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.proj_apply,
    smul_eq_mul,Fin.sum_univ_two,hf,gridPoint,Complex.ofReal_div,Complex.ofReal_natCast,he]
  simp only [torsionEquiv,Equiv.coe_fn_mk,if_true,one_ne_zero,if_false]
  ring

theorem manyPairGridRows
    (Λ η : Option ι × Fin 2 → ℤ × ℤ →+ ℂ)
    (hΛ : ∀ (i : Option ι × Fin 2) (r : Fin 2), τ * (i.1.elim A U)⁻¹ 0 r =
      Λ i (if r = 0 then (1,0) else (0,1)))
    (hη : ∀ (i : Option ι × Fin 2) (r : Fin 2), τ * (i.1.elim A U)⁻¹ 1 r =
      η i (if r = 0 then (1,0) else (0,1)))
    (y : Fin d → ZMod N) (i : Option ι × Fin 2) :
    (manyPairForms h A U).z i (fun j => (gridPoint (torsionEquiv d N y) j : ℂ)) =
      Λ i ((y (h.symm (i.1,0,i.2))).val,(y (h.symm (i.1,1,i.2))).val) / (N : ℂ) ∧
    (manyPairForms h A U).t i (fun j => (gridPoint (torsionEquiv d N y) j : ℂ)) =
      η i ((y (h.symm (i.1,0,i.2))).val,(y (h.symm (i.1,1,i.2))).val) / (N : ℂ) :=
  ⟨manyPairGridRow h A U 0 Λ hΛ y i,manyPairGridRow h A U 1 η hη y i⟩

#print axioms manyPairGridRows
end
end Q484.JointCrystal

