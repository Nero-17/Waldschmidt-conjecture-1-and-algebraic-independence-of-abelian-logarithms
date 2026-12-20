import Q484.SingleCrystal.ChainWindowFW
import Q484.SingleCrystal.ChainWindowMarkedFree
import Q484.SingleCrystal.ChainManySplitPeriods
import Q484.HeightComplex.MarkedArchLegendre

namespace Q484.Height
open Q484.HeightFull MarkedProjection ComplexFactor Q484.JointCrystal
open scoped Classical Matrix
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

structure WindowTowerSource {U : Type} (J : U → Type) [∀ i, Fintype (J i)]
    (G : Type*) [AddCommGroup G] where
  chart : EllipticChart J
  periods : FW.Periods
  Λ : ℤ × ℤ →+ ℂ
  η : ℤ × ℤ →+ ℂ
  π : ℂ →+ G
  det : (twistPeriods Λ η).det = modeTau
  fwData : ∀ i, WindowFW chart periods Λ η i
  period : ∀ k, π (FW.period periods k) = 0

section
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddSection Q484.AddGraph Q484.Local
open Q484.Projection.ProjectiveChart Q484.HeightFull.MarkedArchClassical
open scoped CategoryTheory.MonObj
variable {L U : Type} [Field L] [NumberField L] [Algebra L ℂ] {A : AbelianVariety L}
    {E : VectorExtension A} {e : A.variety.left ⟶ space (Fin 3) L} [IsClosedImmersion e]
    {s : ∀ i, standardObject A e i ⟶ E.total} {c g₂ : L}
    (data : MarkedArchClassical E e s c g₂)
    {J : U → Type} [∀ i, Fintype (J i)]

def windowTowerSource (D : EllipticChart J) (hS : D.S = data.S)
    (hX : D.X = data.X) (hY : D.Y = data.Y) (hζ : D.ζ = data.ζ)
    (wp : data.X = FW.wp data.periods) (horient : 0 < (data.periods.a / data.periods.b).im)
    (legendre : classicalLegendreRelation) (dlmf : DlmfZetaPrime)
    (compact : FW.RainerCompact data.periods) : WindowTowerSource J (A.pointsOver ℂ) where
  chart := D
  periods := data.periods
  Λ := data.Λ
  η := data.quasi
  π := data.projC
  det := by
    have hd := D.hζ
    rw [hζ,hS,hX] at hd
    exact data.chartOmega legendre (classicalZetaDerivative_of_dlmf dlmf) hd
      (fun z _ => congrFun wp z) horient
  fwData := data.chartWindowFW D hS hX wp hY hζ dlmf compact
  period := data.windowPeriod
end

attribute [local instance] modeLabelsFintype
variable {I : Type} [Fintype I] [LinearOrder I]
local notation "Idx" => (I ⊕ (Bool × Fin 2))
local notation "Lab" => Labels (upperMarks (I := I))

structure WindowTowerChart (G : Type*) [AddCommGroup G] (I : Type) [Fintype I] [LinearOrder I] where
  chart : (I ⊕ (Bool × Fin 2)) → EllipticChart (Labels (upperMarks (I := I)))
  Ω₀ : Matrix (Fin 2) (Fin 2) ℂ
  Ω₁ : Matrix (Fin 2) (Fin 2) ℂ
  h₀ : Ω₀.det = modeTau
  h₁ : Ω₁.det = modeTau
  Λ : I ⊕ (Bool × Fin 2) → ℤ × ℤ →+ ℂ
  η : I ⊕ (Bool × Fin 2) → ℤ × ℤ →+ ℂ
  periods : I ⊕ (Bool × Fin 2) → FW.Periods
  π : I ⊕ (Bool × Fin 2) → ℂ →+ G
  fwData : ∀ i, WindowFW (chart i) (periods i) (Λ i) (η i) i
  blocks : ∀ i : I ⊕ (Bool × Fin 2), manyNodeSplitOmega Ω₀ Ω₁ i = twistPeriods (Λ i) (η i)
  period : ∀ i k, π i (FW.period (periods i) k) = 0
  free : ∀ i, LinearIndependent ℤ (fun j => π i ((chart i).q i j))

def chainWindowTowerChart {G₀ G₁ H : Type*} [AddCommGroup G₀] [AddCommGroup G₁] [AddCommGroup H]
    (left : WindowTowerSource Lab G₀) (right : WindowTowerSource Lab G₁)
    (P : I → H) (ind : LinearIndependent ℤ P)
    (φ : ∀ _ : I, G₁ →+ H)
    (labels : ∀ i (j : upperMarks i), φ i (right.π (right.chart.q (.inl i) j)) = P j.val) :
    WindowTowerChart (G₀ × G₁) I := by
  let split {V : Type} (x y : V) : Idx → V :=
    Sum.elim (fun _ => y) (fun a => if a.1 then y else x)
  let π : Idx → ℂ →+ G₀ × G₁ :=
    Sum.elim (fun _ => (0 : ℂ →+ G₀).prod right.π)
      (fun a => if a.1 then (0 : ℂ →+ G₀).prod right.π else left.π.prod 0)
  refine ⟨split left.chart right.chart, twistPeriods left.Λ left.η, twistPeriods right.Λ right.η,
    left.det, right.det, split left.Λ right.Λ, split left.η right.η, split left.periods right.periods,
    π, ?_, ?_, ?_, ?_⟩
  · rintro (i|⟨_|_,j⟩)
    · exact right.fwData _
    · exact left.fwData _
    · exact right.fwData _
  · rintro (i|⟨_|_,j⟩) <;> rfl
  · rintro (i|⟨_|_,j⟩) k
    · exact Prod.ext rfl (right.period k)
    · exact Prod.ext (left.period k) rfl
    · exact Prod.ext rfl (right.period k)
  · exact chainWindowMarkedFree _ π P ind
      (fun i => (φ i).comp (AddMonoidHom.snd G₀ G₁)) labels

#print axioms windowTowerSource
#print axioms chainWindowTowerChart
end
end Q484.Height
