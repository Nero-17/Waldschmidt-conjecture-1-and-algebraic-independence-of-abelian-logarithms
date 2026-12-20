import Q484.Katz.Entry77GridModels
import Q484.Katz.Entry77GridSlopeColumn
import Q484.Katz.Entry77GridSlopeFixed
import Q484.Katz.Entry77GridPeriod
import Q484.Katz.Entry77RepAxis
import Q484.HeightComplex.MarkedEllipticChart
namespace Q484.Katz
open Q484.JointCrystal Q484.Height.ComplexFactor Q484.HeightFull Q484.Crystal Q484.CrystalFull
open Q484.Height Q484.Height.MarkedProjection Q484.Signed.Direct
open Q484.Local Q484.AddChange Q484.Projection.ProjectiveChart
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddSection Q484.AddGraph
open scoped Classical CategoryTheory.MonObj
attribute [local instance] sectionAlgebra
noncomputable section
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency true
set_option maxRecDepth 12000
set_option synthInstance.maxSize 8192
variable {L F K R : Type} [Field L] [NumberField L] [Algebra L ℂ] [Field F] [Algebra L F]
    [NormedField K] [CharZero K] [Field R] [DecidableEq R]
    [Algebra F ℂ] [Algebra F K] [IsScalarTower L F ℂ] [CharZero F] [DecidableEq F]
    {N : ℕ} [NeZero N]
structure Entry77GridAxis (L F K : Type) [Field L] [NumberField L] [Algebra L ℂ] [Field F]
    [Algebra L F] [NormedField K] [CharZero K] [Algebra F ℂ] [Algebra F K]
    [DecidableEq F] (D : WeierstrassCurve R) (N : ℕ) where
  M : ManyNodeVectorModel L
  deg : M.E.degree = 1
  g₂ : L
  data : MarkedArchClassical M.E M.e M.s M.c g₂
  inj : Function.Injective data.Λ
  orient : 0 < (data.periods.a / data.periods.b).im
  wp : data.X = FW.wp data.periods
  hz : ∀ z, data.S z ≠ 0 → HasDerivAt data.ζ (-data.X z) z
  W : WeierstrassCurve.Affine L
  aff : M.A.pointsOver F ≃+ (W.baseChange F).Point
  ha : Nat.card (killedBy N (W.baseChange F).Point) = N^2
  U : WeierstrassCurve K
  f : killedBy N U.toAffine.Point ≃+ killedBy N D.toAffine.Point
  b : D.toAffine.Point → K
  law : JetModelSlopeLaw D U f b
  vC : ℂ →+ ((W.baseChange F).baseChange ℂ).Point
  sur : Function.Surjective vC
  ker : ∀ z, vC z = 0 ↔ ∃ a, data.Λ a = z
  chart : ∀ z, data.S z ≠ 0 → ∃ h, vC z = .some (data.X z) (data.Y z/2) h
  ell : U.IsElliptic
  shortEll : ((W.baseChange F).baseChange K).IsElliptic
  h1 : ((W.baseChange F).baseChange K).a₁ = 0
  h2 : ((W.baseChange F).baseChange K).a₂ = 0
  h3 : ((W.baseChange F).baseChange K).a₃ = 0
  h4 : ((W.baseChange F).baseChange K).a₄ = -U.c₄/48
  h6 : ((W.baseChange F).baseChange K).a₆ = -U.c₆/864

variable {D : WeierstrassCurve R} {d : ℕ}

def Entry77GridAxis.frame (a : Entry77GridAxis L F K D N) := (twistPeriods a.data.Λ a.data.quasi).adjugate
def Entry77GridAxis.ellChart (a : Entry77GridAxis L F K D N) : EllipticChart Entry77Labels :=
  a.data.markedChart (J:=Entry77Labels) (fun _ _ => 0) (fun _ j => Empty.elim j)
    (fun _ j => Empty.elim j) (fun _ j => Empty.elim j) a.hz
def entry77GridCharts (fixed moving : Entry77GridAxis L F K D N) : Entry77Axes → EllipticChart Entry77Labels :=
  fun i => i.1.elim fixed.ellChart (fun _ => moving.ellChart)

variable (h : Fin d ≃ Letter Unit) (card : Nat.card {P : D.toAffine.Point // N • P = 0} = N^2)
include card in
theorem entry77GridModelAxis (fixed a : Entry77GridAxis L F K D N) :
    ∃ e, Entry77GridModel h (algebraMap F K) a.U a.f a.b fixed.frame (fun _ => a.frame)
      (algebraMap F ℂ) (entry77GridCharts fixed a) e := by
  letI := a.ell
  letI := a.shortEll
  obtain ⟨_,_,l₀,l₁,q₀,q₁,_⟩ := entry77GridPeriod a.data a.orient a.wp a.hz
  exact entry77GridSlopeColumns a.M.E a.M.e a.M.s a.M.c a.g₂ a.data a.M.k a.deg a.M.hc a.M.hs
    a.W a.aff a.ha a.inj D a.U a.f card a.b a.law a.vC a.sur a.ker a.chart
    a.h1 a.h2 a.h3 a.h4 a.h6 h fixed.frame (fun _ => a.frame) l₀ l₁ q₀ q₁
    (entry77GridCharts fixed a) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)

include card in
theorem entry77GridModelPair (fixed a₀ a₁ : Entry77GridAxis L F K D N) :
    (∀ j, entry77GridCharts fixed a₁ (none,j) = entry77GridCharts fixed a₀ (none,j)) ∧
    (∃ e, Entry77GridModel h (algebraMap F K) a₀.U a₀.f a₀.b fixed.frame (fun _ => a₀.frame)
      (algebraMap F ℂ) (entry77GridCharts fixed a₀) e) ∧
    (∃ e, Entry77GridModel h (algebraMap F K) a₁.U a₁.f a₁.b fixed.frame (fun _ => a₁.frame)
      (algebraMap F ℂ) (entry77GridCharts fixed a₁) e) :=
  ⟨fun _ => rfl,entry77GridModelAxis h card fixed a₀,entry77GridModelAxis h card fixed a₁⟩
include card in
theorem entry77GridModelTwo (a₀ a₁ : Entry77GridAxis L F K D N) :
    (∀ j, entry77GridCharts a₀ a₁ (none,j) = entry77GridCharts a₀ a₀ (none,j)) ∧
    (∃ e, Entry77GridModel h (algebraMap F K) a₀.U a₀.f a₀.b a₀.frame (fun _ => a₀.frame)
      (algebraMap F ℂ) (entry77GridCharts a₀ a₀) e) ∧
    (∃ e, Entry77GridModel h (algebraMap F K) a₁.U a₁.f a₁.b a₀.frame (fun _ => a₁.frame)
      (algebraMap F ℂ) (entry77GridCharts a₀ a₁) e) ∧
    ∃ basis : (Fin 2 → ZMod N) ≃+ killedBy N a₀.U.toAffine.Point,
      ∀ (x : Multiplicative (Fin (d+1) → ZMod N)) (w : Values (F:=F) Entry77Labels),
      GridManyValues (algebraMap F ℂ) w (periodForms (manyPairIndex h)
        (manyPairPeriod h a₀.frame (fun _ => a₁.frame)) (fun _ => false))
        (entry77GridCharts a₀ a₁) (entry77GridArg x) →
      let P := fun i => basis (entry77GridColumn h x.toAdd (none,i))
      (∀ i, (P i).val ≠ 0) ∧
      (∀ i, algebraMap F K (w.W (none,i)) = affineCoords a₀.U.toAffine (P i).val false + a₀.U.b₂/12) ∧
      (∀ i, algebraMap F K (w.W' (none,i)) = 2*affineCoords a₀.U.toAffine (P i).val true +
        a₀.U.a₁*affineCoords a₀.U.toAffine (P i).val false + a₀.U.a₃) ∧
      (∀ i, algebraMap F K (w.B (none,i)) = a₀.b (a₀.f (P i)).val) := by
  obtain ⟨he,m₀,m₁⟩ := entry77GridModelPair h card a₀ a₀ a₁
  refine ⟨he,m₀,m₁,?_⟩
  letI := a₀.ell
  letI := a₀.shortEll
  obtain ⟨_,_,l₀,l₁,q₀,q₁,_⟩ := entry77GridPeriod a₀.data a₀.orient a₀.wp a₀.hz
  exact entry77GridSlopeFixed a₀.M.E a₀.M.e a₀.M.s a₀.M.c a₀.g₂ a₀.data a₀.M.k a₀.deg a₀.M.hc a₀.M.hs
    a₀.W a₀.aff a₀.ha a₀.inj D a₀.U a₀.f card a₀.b a₀.law a₀.vC a₀.sur a₀.ker a₀.chart
    a₀.h1 a₀.h2 a₀.h3 a₀.h4 a₀.h6 h a₀.frame (fun _ => a₁.frame) l₀ l₁ q₀ q₁
    (entry77GridCharts a₀ a₁) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
#print axioms entry77GridModelPair
#print axioms entry77GridModelTwo
end
end Q484.Katz
