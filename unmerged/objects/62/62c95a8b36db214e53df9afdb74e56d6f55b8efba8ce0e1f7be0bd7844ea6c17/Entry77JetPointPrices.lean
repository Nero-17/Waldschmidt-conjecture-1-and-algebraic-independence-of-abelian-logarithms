import Q484.Katz.Entry77JetPoint
import Q484.Katz.Entry77RecombineMass
import Q484.CrystalFull.JetHeight
import Q484.HeightFull.ChosenManyPsiRename

namespace Q484.Katz
open MvPolynomial Q484.Smooth Q484.CrystalFull
open scoped Classical
set_option maxHeartbeats 3200000
variable {F : Type} [Field F]

theorem entry77JetRename_cancel (q : MvPolynomial Entry77Vars F) :
    rename entry77JetRename.symm (rename entry77JetRename q) = q := by
  have he : (rename entry77JetRename.symm).comp (rename entry77JetRename) =
      AlgHom.id F (MvPolynomial Entry77Vars F) := by
    ext i
    simp
  exact DFunLike.congr_fun he q

theorem entry77JetRename_coeff (q : MvPolynomial Entry77Vars F) (m : Entry77Vars →₀ ℕ) :
    (rename entry77JetRename q).coeff m =
      q.coeff (Finsupp.mapDomain entry77JetRename.symm m) := by
  rw [← coeff_rename_mapDomain entry77JetRename.symm entry77JetRename.symm.injective,
    entry77JetRename_cancel]

theorem entry77JetRename_degree (q : MvPolynomial Entry77Vars F) :
    (rename entry77JetRename q).totalDegree = q.totalDegree := by
  refine le_antisymm (totalDegree_rename_le _ _) ?_
  have h := totalDegree_rename_le entry77JetRename.symm (rename entry77JetRename q)
  rwa [entry77JetRename_cancel] at h

theorem entry77JetRename_mass (q : MvPolynomial Entry77Vars F) (ψ : F →+* ℂ) (b : F) :
    simplexMass (MvPolynomial.map ψ (C b * rename entry77JetRename q)) =
      simplexMass (MvPolynomial.map ψ (C b * q)) := by
  rw [show C b * rename entry77JetRename q = rename entry77JetRename (C b * q) by
    rw [map_mul,rename_C],map_rename]
  refine le_antisymm (entry77RenameMass _ _) ?_
  have h := entry77RenameMass entry77JetRename.symm
    (rename entry77JetRename (MvPolynomial.map ψ (C b * q)))
  rwa [entry77JetRename_cancel] at h

theorem entry77JetRename_integral (q : MvPolynomial Entry77Vars F) (b : F)
    {A : Subring F} (h : C b * q ∈ jetIntegral _ A) :
    C b * rename entry77JetRename q ∈ jetIntegral _ A := by
  rw [show C b * rename entry77JetRename q = rename entry77JetRename (C b * q) by rw [map_mul,rename_C]]
  intro m
  rw [entry77JetRename_coeff]
  exact h _

theorem entry77JetRename_bound {K : Type} [NormedField K] (φ : F →+* K)
    (q : MvPolynomial Entry77Vars F) {B : ℝ}
    (h : ∀ m ∈ q.support, ‖φ (q.coeff m)‖ ≤ B) :
    ∀ m ∈ (rename entry77JetRename q).support,
      ‖φ ((rename entry77JetRename q).coeff m)‖ ≤ B := by
  intro m hm
  rw [mem_support_iff,entry77JetRename_coeff] at hm
  rw [entry77JetRename_coeff]
  exact h _ (mem_support_iff.mpr hm)
#print axioms entry77JetRename_degree
#print axioms entry77JetRename_mass
#print axioms entry77JetRename_integral
#print axioms entry77JetRename_bound
end Q484.Katz
