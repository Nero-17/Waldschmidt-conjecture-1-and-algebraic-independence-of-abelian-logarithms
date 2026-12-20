import Q484.HeightFull.RankArchGeneratedLaw
import Q484.HeightFull.RankArchGeneratedSigma
import Q484.HeightFull.ChosenTowerVectorAdd
namespace Q484.HeightFull
open NumberField CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddSection Q484.AddGraph
open Q484.Local Q484.AddChange Q484.Projection.ProjectiveChart Q484.Height.MarkedProjection
open scoped CategoryTheory.MonObj Classical
open Q484.Crystal Q484.Height Q484.Height.MarkedUnit Q484.HeightGrid Q484.HeightDisk PowerSeries
open Q484.HeightComplex Q484.CrystalFull
set_option maxHeartbeats 3300000
set_option maxRecDepth 12000
set_option synthInstance.maxSize 8192
attribute [local instance] sectionAlgebra
set_option backward.isDefEq.respectTransparency true
variable {K F T L G : Type} [Field K] [NumberField K] [Algebra K ℂ] [NormedField F] [NumberField F]
  [Algebra K F] [AddCommGroup T] [NontriviallyNormedField L] [CharZero L]
  [CompleteSpace L] [IsUltrametricDist L] [AddCommGroup G] {A₀ : AbelianVariety K}
local notation "B" => A₀.pointsOver F

theorem rankArchGeneratedClassical (E : VectorExtension A₀)
    (e₀ : A₀.variety.left ⟶ space (Fin 3) K) [IsClosedImmersion e₀]
    (s₀ : ∀ i, standardObject A₀ e₀ i ⟶ E.total)
    (c g₂ g₃ : K) (model : MarkedArchClassical E e₀ s₀ c g₂)
    (φ : B ≃+ ((markedShort g₂ g₃).baseChange F).Point)
    (compat : ∀ z x y h, φ z = .some x y h →
      ∃ hy : z.toMul.left (⊥ : PrimeSpectrum F) ∈ e₀ ⁻¹ᵁ U K 2, pivotRatios e₀ 2 z hy = ![x,y,1])
    (τ : F →ₐ[K] ℂ) (k : Fin E.degree) (deg : E.degree = 1) (hc : c ≠ 0)
    (hs₀ : ∀ i, s₀ i ≫ E.projection = standardMap A₀ e₀ i)
    (lg : ((markedShort g₂ g₃).baseChange F).Point → ℂ)
    (law : ∀ a, model.projC (lg a) = restrictPoints A₀.variety (changeArrow τ) (φ.symm a))
    (D : SigmaExtension ((markedShort g₂ g₃).baseChange F).Point F) (b : B)
    (p : T →+ B) (κ : p.ker ≃+ Additive Fˣ) (S : B → T) (hs : ∀ c, p (S c) = c)
    (hμ : ∀ u v, κ ⟨S u + S v - S (u+v), by
      change p _ = 0
      rw [map_sub,map_add,hs,hs,hs,sub_self]⟩ = D.μ (φ u) (φ v) (φ b))
    {I C : Type} [AddCommGroup C] {N : ℕ}
    (U : AddSubgroup G) (hT : killedBy N G ≤ U)
    (π : I → G →+ B) (row : I) (fT : G →+ T) (pf : ∀ x, p (fT x) = π row x)
    (coords : killedBy N B ≃+ ZMod N × ZMod N)
    (basis : killedBy N G ≃+ (I → ZMod N × ZMod N) × C)
    (hbetti : ∀ a i, π i (basis.symm a).val = (coords.symm (a.1 i)).val)
    (R : U)
    (h : U →+ E.ambientPoints F) (proj : ∀ r, E.project _ (h r) = π row r.val)
    (realize : ∀ a b c, τ ((D.μ a b c).toMul : F) = sigmaMultiply model.S (lg a) (lg b) (lg c))
    (σ : F →+* L) (mark : φ b ≠ 0)
    (Λ : PeriodPair) (ex : model.X = Λ.weierstrassP) (ey : model.Y = Λ.derivWeierstrassP)
    (zero : ∀ w ∈ Λ.lattice, model.S w = 0)
    (dz : ∀ w, model.S w ≠ 0 → HasDerivAt model.ζ (-Λ.weierstrassP w) w)
    (hf₂ : algebraMap K ℂ g₂ = Λ.g₂) (hf₃ : algebraMap K ℂ g₃ = Λ.g₃)
    (prime : ℕ) [hp : Fact prime.Prime] [NormedAlgebra ℚ_[prime] L]
    (M₀ : WeierstrassCurve F) [(M₀.map σ).IsElliptic] (W Z : PowerSeries L)
    (h1 : ‖(M₀.map σ).a₁‖ ≤ 1) (h2 : ‖(M₀.map σ).a₂‖ ≤ 1) (h3 : ‖(M₀.map σ).a₃‖ ≤ 1)
    (h4 : ‖(M₀.map σ).a₄‖ ≤ 1) (h6 : ‖(M₀.map σ).a₆‖ ≤ 1)
    (hw : LongWEquation (M₀.map σ) W)
    (hflow : derivative (PowerSeries.X*Z) = PowerSeries.subst (PowerSeries.X*Z) (longField (M₀.map σ) W))
    (hg₂ : σ (algebraMap K F g₂) = (M₀.map σ).c₄/12) (hg₃ : σ (algebraMap K F g₃) = (M₀.map σ).c₆/216)
    (a : U) (kill : N • a = 0)
    {z t q : L}
    (hz : ‖z‖ ≤ ((prime:ℝ)^6)⁻¹) (ht : ‖t‖ ≤ ((prime:ℝ)^6)⁻¹) (hq : ‖q‖ ≤ ((prime:ℝ)^6)⁻¹)
    (nz₀ : z ≠ 0) (nq : q ≠ 0) 
    (hR : φ (π row R.val) ≠ 0) (hRb : φ (π row R.val) + φ b ≠ 0)
    (H : AddSubgroup (M₀.map σ).toAffine.Point) (e : parameterDisk prime L ≃+ H)
    (he : ∀ q : parameterDisk prime L, (e q).val = longGroupPoint (M₀.map σ) W Z q.val)
    (P : ((markedShort g₂ g₃).baseChange F).Point →+ (M₀.map σ).toAffine.Point) (inj : Function.Injective P)
    (ez : P (φ (π row R.val)) = (e ⟨z,hz⟩).val) (eq : P (φ b) = (e ⟨q,hq⟩).val)
    (hx : ∀ u, u ≠ 0 → σ (markedX u) = affineCoords (M₀.map σ).toAffine (P u) false + (M₀.map σ).b₂/12)
    (hy : ∀ u, u ≠ 0 → σ (markedY u) = 2*affineCoords (M₀.map σ).toAffine (P u) true +
      (M₀.map σ).a₁*affineCoords (M₀.map σ).toAffine (P u) false + (M₀.map σ).a₃)
    (value : σ (rankArchTorusSectionBeta E e₀ s₀ c k (h R)) = t - longL (M₀.map σ) W Z z)
    (pos : 0 < N) (cop : ¬ prime ∣ N)
    (b₀ : M₀.toAffine.Point → F)
    (law₀ : JetModelSlopeLaw M₀ M₀ (AddEquiv.refl (killedBy N M₀.toAffine.Point)) b₀)
    (C₀ : WeierstrassCurve.Affine ℂ) (u₀ : ℂ →+ C₀.Point)
    (aff : ∀ w, model.S w ≠ 0 → ∃ he, u₀ w = WeierstrassCurve.Affine.Point.some
      (Λ.weierstrassP w) (Λ.derivWeierstrassP w/2) he)
    (d1 : C₀.a₁ = 0) (d2 : C₀.a₂ = 0) (d3 : C₀.a₃ = 0)
    (θ : B ≃+ M₀.toAffine.Point)
    (size : Nat.card {a : (M₀.map σ).toAffine.Point // N • a = 0} = N^2)
    (label : ∀ u, P (φ u) = jetPointMap M₀ σ (θ u))
    (hb : ∀ r, N • r = 0 → θ (π row r.val) ≠ 0 → rankArchTorusSectionBeta E e₀ s₀ c k (h r) = b₀ (θ (π row r.val)))
    (div : ∀ r : U, ∃ m : ℤ, N • r.val = m • R.val)
    (axis : ∀ r w, φ (π row r.val) = 0 ∨ φ (π row w.val) = 0 ∨
        φ (π row r.val) + φ (π row w.val) = 0 → rankArchTorusSectionBeta E e₀ s₀ c k (h (r+w)) = rankArchTorusSectionBeta E e₀ s₀ c k (h r) + rankArchTorusSectionBeta E e₀ s₀ c k (h w))
    (v : L) :
    let good := fun u : U => rankArchTorusRow (π row) (H.comap (P.comp φ.toAddMonoidHom)) u.val ≠ 0
    ∀ (_ : good a) (_ : good (R+a)),
    let s := -2*markedX (φ b)/markedY (φ b)
    let M := longX W⁻¹ Z (M₀.map σ).b₂
    let V := fun i : U => hValue (initialH M (σ (markedX (φ (π row i.val)))) (σ (markedY (φ (π row i.val))))
        (σ (rankArchTorusSectionBeta E e₀ s₀ c k (h i))) (σ (algebraMap K F g₂))) q
    let w := σ s * ((z+q)*hValue (sigmaSeries M) (z+q)) /
        (z*hValue (sigmaSeries M) z*(q*hValue (sigmaSeries M) q))*NormedSpace.exp (-t*q)
    ∀ (base : σ (s * (markedCoordinate p κ S hs (fT R.val) : F)) / w = v),
    let ρ := fun u : U => s * (markedCoordinate p κ S hs (fT u.val) : F)
    (∀ u, good u → σ (ρ u) / V u ≠ 0) ∧
    (∀ u t, good u → good t → good (u+t) →
      σ (ρ (u+t)) / V (u+t) = σ (ρ u) / V u * (σ (ρ t) / V t)) ∧
    ∃ u, good u ∧ σ (ρ (R+u)) / V (R+u) = v * (σ (ρ u) / V u) := by
  let d := rankArchGeneratedSigma E e₀ s₀ c g₂ g₃ model φ compat τ lg law
  have hinj := (vectorPairScale E (algebraMap K ℂ) (fun _ => c) deg
    (fun he => hc (congrFun he k))).1
  have read := rankArchTorusSectionRead E e₀ s₀ c g₂ model k τ deg hc hs₀ h
    ((π row).comp U.subtype) φ proj
  have kernel (z w : ℂ) : model.expV (z,w) = 0 ↔ ∃ v, model.Λ v = z ∧ model.quasi v = w := by
    constructor
    · intro hz
      obtain ⟨m,hm⟩ := (model.exactness z).mp (model.proj z w hz)
      refine ⟨m,hm,sub_eq_zero.mp (model.vertical _ ?_)⟩
      have hx : (0,model.quasi m - w) = (model.Λ m,model.quasi m) - (z,w) := by
        rw [hm,Prod.mk_sub_mk,sub_self]
      rw [hx,map_sub,model.periodV,hz,sub_self]
    · rintro ⟨m,rfl,rfl⟩
      exact model.periodV m
  exact Q484.Height.rankArchGeneratedLaw D φ b p κ S hs hμ U hT π row fT pf coords basis hbetti R d realize
    σ mark (fun x => rankArchTorusSectionBeta E e₀ s₀ c k (h x)) model.expV _ hinj
    (vectorLocalAtZero E e₀ s₀) ((restrictPoints E.total (changeArrow τ)).comp h)
    kernel model.ch read Λ ex ey zero dz (algebraMap K F g₃)
    ((τ.commutes g₂).trans hf₂) ((τ.commutes g₃).trans hf₃) prime M₀ W Z h1 h2 h3 h4 h6 hw hflow
    hg₂ hg₃ a kill hz ht hq nz₀ nq hR hRb H e he P inj ez eq hx hy value pos cop b₀ law₀ C₀ u₀ aff
    d1 d2 d3 θ size label hb div axis v
#print axioms rankArchGeneratedClassical
end Q484.HeightFull
