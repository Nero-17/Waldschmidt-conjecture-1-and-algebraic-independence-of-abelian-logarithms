import Q484.HeightFull.MarkedAffineGerm
import Q484.HeightFull.VectorOpenSquare
namespace Q484.HeightFull
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry Q484.AddChange Q484.AddSection
open Q484.Projection.ProjectiveChart Filter Topology Q484.Height.IntegralTorus
open scoped CategoryTheory.MonObj
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency false

variable {K I : Type} [Field K] [Algebra K ℂ] {A : AbelianVariety K}
    {T : Over (Spec (.of K))} [GrpObj T] [IsCommMonObj T]
    (π : T ⟶ A.variety) [IsMonHom π] (inc : schemeTorus K Unit ⟶ T)
    {t : schemeTorus K Unit ⟶ Over.mk (𝟙 (Spec (.of K)))} (sq : IsPullback inc t π 1)
    (U : ℂ → A.variety.left.Opens)
    (hU : ∀ x, IsAffineOpen (U x))
    (s : ∀ x, vectorOpen A (U x) ⟶ T)
    (hs : ∀ x, s x ≫ π = vectorOpenMap A (U x))
    (u : ℂ →+ A.pointsOver ℂ)
local notation "Pt" => schemePoints T (Over.mk (fieldSpecMap K ℂ))

include sq hU hs in
theorem markedUnitAffineSmooth (readC : Pt → ℂ)
    (read : ∀ c : ℂˣ, readC (Additive.ofMul (unitPoint K ℂ Unit (fun _ => Additive.ofMul c) ≫ inc)) = (c : ℂ))
    (r : ℂ → ℂ → Pt) (charts : ∀ x, ∃ y : ℂ → (Over.mk (fieldSpecMap K ℂ) ⟶ vectorOpen A (U x)),
      (∀ f, AnalyticAt ℂ (fun z => ev (y z) f) x) ∧
      ∀ᶠ z in 𝓝 x, y z ≫ vectorOpenMap A (U x) = (u z).toMul ∧
        r x z = Additive.ofMul (y z ≫ s x))
    (v : ℂ) (b : Pt) (atv : r v v = b) :
    ∀ x, AnalyticAt ℂ (fun z => readC (r x z + b - r (x+v) (z+v))) x := by
  intro x
  choose y hy he using charts
  let a : Fin 3 → ℂ := ![x,v,x+v]
  let l : Fin 3 → ℂ → ℂ := ![id,fun _ => v,fun z => z+v]
  have ha : AnalyticAt ℂ (fun t : ℂ => t+v) x := analyticAt_id.add analyticAt_const
  rw [← atv]
  refine markedAffineGerm π inc sq (fun i => vectorOpen A (U (a i))) (fun i => hU (a i))
    (fun i => vectorOpenMap A (U (a i))) (fun i => s (a i)) (fun i => hs (a i))
    readC read ![r x,fun _ => r v v,fun z => r (x+v) (z+v)] x
    (fun i z => y (a i) (l i z)) ?_ ?_
  · intro i f
    fin_cases i
    · exact hy x f
    · change AnalyticAt ℂ (fun _ : ℂ => ev (y v v) f) x
      exact analyticAt_const
    · exact (hy (x+v) f).comp (f := fun z : ℂ => z+v) ha
  · obtain ⟨pv,rv⟩ := (he v).self_of_nhds
    filter_upwards [he x,ha.continuousAt.eventually (he (x+v))] with z hz hw
    constructor
    · change (y x z ≫ vectorOpenMap A (U x)) * (y v v ≫ vectorOpenMap A (U v)) =
        y (x+v) (z+v) ≫ vectorOpenMap A (U (x+v))
      rw [hz.1,pv,hw.1]
      exact congrArg Additive.toMul (map_add u z v).symm
    · intro i
      fin_cases i
      · exact hz.2
      · exact rv
      · exact hw.2

include sq hU hs in
theorem markedUnitAffineComparisonSmooth {H B : Type} [AddCommGroup H] [AddCommGroup B]
    (φ : H →+ B) (bad : Set H) (log : B → ℂ)
    (baseMap : B →+ A.pointsOver ℂ) (sec : A.pointsOver ℂ → Pt)
    (i : Additive ℂˣ →+ Pt)
    (hi : ∀ c : ℂˣ, i (Additive.ofMul c) =
      Additive.ofMul (unitPoint K ℂ Unit (fun _ => Additive.ofMul c) ≫ inc))
    (readC : Pt → ℂ) (read : ∀ c : ℂˣ, readC (i (Additive.ofMul c)) = c)
    (r : ℂ → ℂ → Pt) (charts : ∀ x, ∃ y : ℂ → (Over.mk (fieldSpecMap K ℂ) ⟶ vectorOpen A (U x)),
      (∀ f, AnalyticAt ℂ (fun z => ev (y z) f) x) ∧
      ∀ᶠ z in 𝓝 x, y z ≫ vectorOpenMap A (U x) = (u z).toMul ∧
        r x z = Additive.ofMul (y z ≫ s x))
    (atv : ∀ a, a ∉ bad → r (log (φ a)) (log (φ a)) = sec (baseMap (φ a))) :
    ∀ a, a ∉ bad → ∀ x, AnalyticAt ℂ (fun z =>
      readC (r x z + sec (baseMap (φ a)) - r (x+log (φ a)) (z+log (φ a)))) x := by
  intro a ha
  exact markedUnitAffineSmooth π inc sq U hU s hs u readC (fun c => by rw [← hi,read])
    r charts _ _ (atv a ha)

#print axioms markedUnitAffineSmooth
#print axioms markedUnitAffineComparisonSmooth
end Q484.HeightFull

