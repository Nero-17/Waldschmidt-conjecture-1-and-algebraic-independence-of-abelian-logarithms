import JMapSevenN6SectionStalkBasis
import JMapSevenN6ChartTensorPower

open CategoryTheory AlgebraicGeometry
namespace Q484.Projection
noncomputable section
open N6Power
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option synthInstance.maxSize 4096

variable {X : Scheme.{0}} (L : X.Modules) (h : Γ(L,⊤)) (M : ℕ)

def n6SectionPowerValue (W : X.Opens) : Γ(tensorPower L M,W) :=
  power L M W (fun _ => n6SectionValue L h W)

theorem n6SectionPowerBijective (W : X.Opens) (hw : W ≤ n6SectionStalkOpen L h) :
    Function.Bijective (fun r : Γ(X,W) => r • n6SectionPowerValue L h M W) := by
  apply power_basis L M W (n6SectionValue L h W)
  intro V hv
  rw [n6SectionValue_res]
  exact n6SectionStalkBasis L h V (hv.trans hw)

def n6SectionPowerEquiv (W : X.Opens) (hw : W ≤ n6SectionStalkOpen L h) :
    Γ(X,W) ≃ₗ[Γ(X,W)] Γ(tensorPower L M,W) :=
  LinearEquiv.ofBijective (LinearMap.toSpanSingleton _ _ (n6SectionPowerValue L h M W))
    (n6SectionPowerBijective L h M W hw)

def n6SectionQuotient (W : X.Opens) (hw : W ≤ n6SectionStalkOpen L h) :
    Γ(tensorPower L M,W) ≃ₗ[Γ(X,W)] Γ(X,W) :=
  (n6SectionPowerEquiv L h M W hw).symm

theorem n6SectionQuotient_mul (W : X.Opens) (hw : W ≤ n6SectionStalkOpen L h)
    (s : Γ(tensorPower L M,W)) :
    n6SectionQuotient L h M W hw s • n6SectionPowerValue L h M W = s :=
  (n6SectionPowerEquiv L h M W hw).apply_symm_apply s

theorem n6SectionPowerMul_res {V W : X.Opens} (hv : V ≤ W) (r : Γ(X,W)) :
    (tensorPower L M).presheaf.map (homOfLE hv).op (r • n6SectionPowerValue L h M W) =
      X.presheaf.map (homOfLE hv).op r • n6SectionPowerValue L h M V := by
  rw [Scheme.Modules.map_smul]
  unfold n6SectionPowerValue
  rw [power_restrict]
  simp only [n6SectionValue_res]

theorem n6AllSectionCoordinates (W : X.Opens) (hw : W ≤ n6SectionStalkOpen L h) :
    Function.Bijective (fun r : Γ(X,W) =>
      r • power L M W (fun _ => n6SectionValue L h W)) ∧
    (∀ r : Γ(X,W), n6SectionQuotient L h M W hw
      (r • power L M W (fun _ => n6SectionValue L h W)) = r) ∧
    ∀ s : Γ(tensorPower L M,W),
      n6SectionQuotient L h M W hw s • power L M W (fun _ => n6SectionValue L h W) = s ∧
      (∃! r : Γ(X,W), r • power L M W (fun _ => n6SectionValue L h W) = s) ∧
      ∀ (V : X.Opens) (hv : V ≤ W),
        n6SectionQuotient L h M V (hv.trans hw)
          ((tensorPower L M).presheaf.map (homOfLE hv).op s) =
        X.presheaf.map (homOfLE hv).op (n6SectionQuotient L h M W hw s) := by
  have bij := n6SectionPowerBijective L h M W hw
  refine ⟨bij, fun r => (n6SectionPowerEquiv L h M W hw).symm_apply_apply r, ?_⟩
  intro s
  have eq := n6SectionQuotient_mul L h M W hw s
  refine ⟨eq, ⟨_, eq, fun r hr => bij.1 (hr.trans eq.symm)⟩, ?_⟩
  intro V hv
  apply (n6SectionPowerBijective L h M V (hv.trans hw)).1
  exact (n6SectionQuotient_mul L h M V (hv.trans hw) _).trans
    ((congrArg (fun t => (tensorPower L M).presheaf.map (homOfLE hv).op t) eq.symm).trans
      (n6SectionPowerMul_res L h M hv _))

#print axioms n6SectionPowerBijective
#print axioms n6SectionPowerMul_res
#print axioms n6AllSectionCoordinates
end
end Q484.Projection
