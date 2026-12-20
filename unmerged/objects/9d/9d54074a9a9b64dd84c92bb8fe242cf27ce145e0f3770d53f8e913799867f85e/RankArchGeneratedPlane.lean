import Q484.HeightFull.RankArchGeneratedClassical
import Q484.HeightFull.RankArchGeneratedBeta
import Q484.HeightFull.RankArchGeneratedPlaneAxis
import Q484.HeightComplex.RankArchDiskLongJet
namespace Q484.HeightFull
open NumberField CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddSection Q484.AddGraph
open Q484.Local Q484.AddChange Q484.Projection.ProjectiveChart Q484.Height.MarkedProjection
open scoped CategoryTheory.MonObj Classical
open Q484.Crystal Q484.Height Q484.Height.MarkedUnit Q484.HeightGrid Q484.HeightDisk PowerSeries
open Q484.Main Q484.HeightComplex Q484.CrystalFull
set_option maxHeartbeats 3300000
set_option maxRecDepth 12000
set_option synthInstance.maxSize 8192
attribute [local instance] sectionAlgebra
set_option backward.isDefEq.respectTransparency true
variable {K F T L G : Type} [Field K] [NumberField K] [Algebra K ℂ] [NormedField F] [NumberField F]
  [Algebra K F] [AddCommGroup T] [NontriviallyNormedField L] [CharZero L]
  [CompleteSpace L] [IsUltrametricDist L] [AddCommGroup G] {A₀ : AbelianVariety K}
local notation "B" => A₀.pointsOver F

theorem rankArchGeneratedPlane (E : VectorExtension A₀)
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
    (U : AddSubgroup G) (Q : G) (hU : U = AddSubgroup.zmultiples Q ⊔ killedBy N G)
    (π : I → G →+ B) (row : I) (fT : G →+ T) (pf : ∀ x, p (fT x) = π row x)
    (coords : killedBy N B ≃+ ZMod N × ZMod N)
    (basis : killedBy N G ≃+ (I → ZMod N × ZMod N) × C)
    (hbetti : ∀ a i, π i (basis.symm a).val = (coords.symm (a.1 i)).val)
    (R : U)
    (h : U →+ E.ambientPoints F) (proj : ∀ r, E.project _ (h r) = π row r.val)
    (hQ : N • Q = R.val) (free : ∀ m : ℤ, m • π row R.val = 0 → m = 0)
    (killV : ∀ x, N • x = 0 → π row x.val = 0 → h x = 0)
    (he₀ : e₀ ≫ projection (Fin 3) K = A₀.variety.hom) (l₁ l₂ : K)
    (image : Set.range e₀ = ↑(vectorCubicSet l₁ l₂))
    (realize : ∀ a b c, τ ((D.μ a b c).toMul : F) = sigmaMultiply model.S (lg a) (lg b) (lg c))
    (σ : F →+* L) (mark : φ b ≠ 0)
    (Λ : PeriodPair) (ex : model.X = Λ.weierstrassP) (ey : model.Y = Λ.derivWeierstrassP)
    (zero : ∀ w ∈ Λ.lattice, model.S w = 0)
    (dz : ∀ w, model.S w ≠ 0 → HasDerivAt model.ζ (-Λ.weierstrassP w) w)
    (hf₂ : algebraMap K ℂ g₂ = Λ.g₂) (hf₃ : algebraMap K ℂ g₃ = Λ.g₃)
    (prime : ℕ) [hp : Fact prime.Prime] [NormedAlgebra ℚ_[prime] L]
    (M₀ : WeierstrassCurve F) [M₀.IsElliptic] [((markedShort g₂ g₃).baseChange F).IsElliptic] [(M₀.map σ).IsElliptic] (W Z : PowerSeries L)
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
    (r4 : ((markedShort g₂ g₃).baseChange F).a₄ = -M₀.c₄/48)
    (r6 : ((markedShort g₂ g₃).baseChange F).a₆ = -M₀.c₆/864)
    (s4 : σ ((markedShort g₂ g₃).baseChange F).a₄ = -(M₀.map σ).c₄/48)
    (s6 : σ ((markedShort g₂ g₃).baseChange F).a₆ = -(M₀.map σ).c₆/864)
    (ez : rankArchDiskLong ((markedShort g₂ g₃).baseChange F) σ (M₀.map σ) (map_zero (algebraMap K F)) (map_zero (algebraMap K F)) (map_zero (algebraMap K F)) s4 s6
      (φ (π row R.val)) = (e ⟨z,hz⟩).val)
    (eq : rankArchDiskLong ((markedShort g₂ g₃).baseChange F) σ (M₀.map σ) (map_zero (algebraMap K F)) (map_zero (algebraMap K F)) (map_zero (algebraMap K F)) s4 s6
      (φ b) = (e ⟨q,hq⟩).val)
    (value : σ (rankArchTorusSectionBeta E e₀ s₀ c k (h R)) = t - longL (M₀.map σ) W Z z)
    (pos : 0 < N) (cop : ¬ prime ∣ N)
    (b₀ : M₀.toAffine.Point → F)
    (law₀ : JetModelSlopeLaw M₀ M₀ (AddEquiv.refl (killedBy N M₀.toAffine.Point)) b₀)
    (C₀ : WeierstrassCurve.Affine ℂ) (u₀ : ℂ →+ C₀.Point)
    (aff : ∀ w, model.S w ≠ 0 → ∃ he, u₀ w = WeierstrassCurve.Affine.Point.some
      (Λ.weierstrassP w) (Λ.derivWeierstrassP w/2) he)
    (d1 : C₀.a₁ = 0) (d2 : C₀.a₂ = 0) (d3 : C₀.a₃ = 0)
    (size : Nat.card {a : (M₀.map σ).toAffine.Point // N • a = 0} = N^2)
    (v : L) :
    let P := rankArchDiskLong ((markedShort g₂ g₃).baseChange F) σ (M₀.map σ) (map_zero (algebraMap K F)) (map_zero (algebraMap K F)) (map_zero (algebraMap K F)) s4 s6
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
  subst U
  intro P
  let U' := AddSubgroup.zmultiples Q ⊔ killedBy N G
  letI : NeZero N := ⟨pos.ne'⟩
  letI : Algebra F ℂ := τ.toRingHom.toAlgebra
  let D₀ := (markedShort g₂ g₃).baseChange F
  have dr1 : D₀.a₁ = 0 := map_zero (algebraMap K F)
  have dr2 : D₀.a₂ = 0 := map_zero (algebraMap K F)
  have dr3 : D₀.a₃ = 0 := map_zero (algebraMap K F)
  let θ := φ.trans (gridModelEquiv M₀.toAffine D₀ dr1 dr2 dr3 r4 r6).symm
  have axis := rankArchGeneratedPlaneAxis E e₀ s₀ c g₂ model k τ deg hc hs₀ (π row) φ
    R.val Q hQ free h proj killV he₀ l₁ l₂ image D₀ φ compat
  have hb := rankArchGeneratedBeta E e₀ s₀ c k M₀.toAffine D₀ dr1 dr2 dr3 r4 r6 φ compat
    g₂ model τ deg hc hs₀ he₀ l₁ l₂ image coords b₀ law₀ U' π row h proj
  have div (r : U') : ∃ m : ℤ, N • r.val = m • R.val := by
    obtain ⟨w,hw',t,ht',ep⟩ := AddSubgroup.mem_sup.mp r.property
    obtain ⟨m,rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hw'
    exact ⟨m,by rw [← ep,smul_add,show N • t = 0 from ht',add_zero,smul_comm,hQ]⟩
  obtain ⟨inj,hx,hy⟩ := rankArchDiskLong_spec D₀ σ (M₀.map σ) dr1 dr2 dr3 s4 s6
  have label (u : B) : P (φ u) = jetPointMap M₀ σ (θ u) :=
    rankArchDiskLongJet M₀ D₀ σ dr1 dr2 dr3 r4 r6 s4 s6 _
  have ax (r w : U') := axis r w
  simp only [proj] at ax
  exact rankArchGeneratedClassical E e₀ s₀ c g₂ g₃ model φ compat τ k deg hc hs₀ lg law D b
    p κ S hs hμ U' le_sup_right π row fT pf coords basis hbetti R h proj realize σ mark Λ ex ey
    zero dz hf₂ hf₃ prime M₀ W Z h1 h2 h3 h4 h6 hw hflow hg₂ hg₃ a kill hz ht hq nz₀ nq hR hRb H e he
    P inj ez eq hx hy value pos cop b₀ law₀ C₀ u₀ aff d1 d2 d3 θ size label hb div ax v
#print axioms rankArchGeneratedPlane
end Q484.HeightFull
