import Q484.HeightFull.RankArchTorusVectorPeriod
import Q484.HeightFull.RankArchTorusLabelLaw
import Q484.HeightFull.RankArchTorusXYBound
open scoped Classical
open Q484.Crystal Q484.CrystalFull
namespace Q484.Height
open Q484.HeightFull MarkedProjection MarkedUnit Q484.HeightDisk
open Q484.HeightComplex Q484.HeightGrid PowerSeries NormedSpace
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency true
variable {B A F T L G : Type} [AddCommGroup B] [AddCommGroup A]
  [NormedField F] [DecidableEq F] [CharZero F] [AddCommGroup T] [NontriviallyNormedField L] [CharZero L]
  [CompleteSpace L] [IsUltrametricDist L] [AddCommGroup G]

attribute [local instance] MarkedArchSigmaData.group
theorem rankArchTorusModelPeriod (D : SigmaExtension A F) (φ : B →+ A) (b : B)
    (p : T →+ B) (κ : p.ker ≃+ Additive Fˣ) (S : B → T) (hs : ∀ c, p (S c) = c)
    (ψ : T →+ D.Point (φ b))
    (proj : ∀ y, (ψ y).base = φ (p y))
    (ker : ∀ a, ψ (κ.symm a).val = ⟨0,a⟩)
    (lift : G →+ T) (good : G → Prop) (R : G)
    (sec : ∀ g, good g ∨ g = R →
      ψ (S (p (lift g))) = D.zeroSection (φ b) (φ (p (lift g))))
    {f : F →+* ℂ} {g₂ : F} {x y : A → F} {S₀ : ℂ → ℂ} {lg : A → ℂ}
    (d : MarkedArchSigmaData f g₂ x y S₀ lg)
    (realize : ∀ a b c, f ((D.μ a b c).toMul : F) = sigmaMultiply S₀ (lg a) (lg b) (lg c))
    (σ : F →+* L) (mark : φ b ≠ 0)
    (β : G → F) {V : Type} [AddCommGroup V]
    (expV : (ℂ × ℂ) →+ V) (i : ℂ →+ V) (hi : Function.Injective i)
    (secV : d.C → V) (h : G →+ V)
    (kernel : ∀ z w, expV (z,w) = 0 ↔ ∃ v, d.Λ v = z ∧ d.quasi v = w)
    (chart : ∀ z b, d.proj z ≠ 0 → expV (z,b + d.ζ z) = secV (d.proj z) + i b)
    (read : ∀ g, φ (p (lift g)) ≠ 0 → h g = secV (d.emb (φ (p (lift g)))) + i (f (β g)))
    (Λ : PeriodPair) (ex : d.X = Λ.weierstrassP) (ey : d.Y = Λ.derivWeierstrassP)
    (zero : ∀ w ∈ Λ.lattice, S₀ w = 0)
    (dz : ∀ w, S₀ w ≠ 0 → HasDerivAt d.ζ (-Λ.weierstrassP w) w)
    (g₃ : F) (hf₂ : f g₂ = Λ.g₂) (hf₃ : f g₃ = Λ.g₃)
    (prime : ℕ) [hp : Fact prime.Prime] [NormedAlgebra ℚ_[prime] L]
    (M₀ : WeierstrassCurve F) [(M₀.map σ).IsElliptic] (W Z : PowerSeries L)
    (h1 : ‖(M₀.map σ).a₁‖ ≤ 1) (h2 : ‖(M₀.map σ).a₂‖ ≤ 1) (h3 : ‖(M₀.map σ).a₃‖ ≤ 1)
    (h4 : ‖(M₀.map σ).a₄‖ ≤ 1) (h6 : ‖(M₀.map σ).a₆‖ ≤ 1)
    (hw : LongWEquation (M₀.map σ) W)
    (hflow : derivative (X*Z) = PowerSeries.subst (X*Z) (longField (M₀.map σ) W))
    (hg₂ : σ g₂ = (M₀.map σ).c₄/12) (hg₃ : σ g₃ = (M₀.map σ).c₆/216)
    (bb : ∀ a, good a → ‖σ (β a)‖ ≤ (prime:ℝ)^2)
    (a : G) (ha : good a) (hra : good (R+a))
    {z t q : L}
    (hz : ‖z‖ ≤ ((prime:ℝ)^6)⁻¹) (ht : ‖t‖ ≤ ((prime:ℝ)^6)⁻¹) (hq : ‖q‖ ≤ ((prime:ℝ)^6)⁻¹)
    (nz₀ : z ≠ 0) (nq : q ≠ 0) 
    (hR : φ (p (lift R)) ≠ 0) (hRb : φ (p (lift R)) + φ b ≠ 0)
    (H : AddSubgroup (M₀.map σ).toAffine.Point) (e : parameterDisk prime L ≃+ H)
    (he : ∀ q : parameterDisk prime L, (e q).val = longGroupPoint (M₀.map σ) W Z q.val)
    (P : A →+ (M₀.map σ).toAffine.Point) (inj : Function.Injective P)
    (ez : P (φ (p (lift R))) = (e ⟨z,hz⟩).val) (eq : P (φ b) = (e ⟨q,hq⟩).val)
    (hx : ∀ u, u ≠ 0 → σ (x u) = affineCoords (M₀.map σ).toAffine (P u) false + (M₀.map σ).b₂/12)
    (hy : ∀ u, u ≠ 0 → σ (y u) = 2*affineCoords (M₀.map σ).toAffine (P u) true +
      (M₀.map σ).a₁*affineCoords (M₀.map σ).toAffine (P u) false + (M₀.map σ).a₃)
    (value : σ (β R) = t - longL (M₀.map σ) W Z z)
    {N : ℕ} (pos : 0 < N) (cop : ¬ prime ∣ N)
    (card : Nat.card (killedBy N M₀.toAffine.Point) = N^2)
    (b₀ : M₀.toAffine.Point → F)
    (law₀ : JetModelSlopeLaw M₀ M₀ (AddEquiv.refl (killedBy N M₀.toAffine.Point)) b₀)
    (C₀ : WeierstrassCurve.Affine ℂ) (u₀ : ℂ →+ C₀.Point)
    (aff : ∀ w, S₀ w ≠ 0 → ∃ he, u₀ w = WeierstrassCurve.Affine.Point.some
      (Λ.weierstrassP w) (Λ.derivWeierstrassP w/2) he)
    (d1 : C₀.a₁ = 0) (d2 : C₀.a₂ = 0) (d3 : C₀.a₃ = 0)
    (U : killedBy N M₀.toAffine.Point)
    (label : P (φ (p (lift a))) = jetPointMap M₀ σ U.val) (hb : β a = b₀ U.val)
    (mem : ∀ i, good i → i ∈ rankArchDiskSubgroup (φ.comp (p.comp lift)) (H.comap P) N)
    (out : ∀ i, good i → φ (p (lift i)) ∉ H.comap P) (v : L) :
    let s := -2*x (φ b)/y (φ b)
    let M := longX W⁻¹ Z (M₀.map σ).b₂
    let V := fun i => hValue (initialH M (σ (x (φ (p (lift i))))) (σ (y (φ (p (lift i)))))
        (σ (β i)) (σ g₂)) q
    let w := σ s * ((z+q)*hValue (sigmaSeries M) (z+q)) /
        (z*hValue (sigmaSeries M) z*(q*hValue (sigmaSeries M) q))*NormedSpace.exp (-t*q)
    ∀ (base : σ (s * (markedCoordinate p κ S hs (lift R) : F)) / w = v),
    let ρ := fun u => s * (markedCoordinate p κ S hs (lift u) : F)
    (∀ u, good u → σ (ρ u) / V u ≠ 0) ∧
    (∀ u t, good u → good t → good (u+t) →
      σ (ρ (u+t)) / V (u+t) = σ (ρ u) / V u * (σ (ρ t) / V t)) ∧
    ∃ u, good u ∧ σ (ρ (R+u)) / V (R+u) = v * (σ (ρ u) / V u) := by
  let π := φ.comp (p.comp lift)
  have hc : P (φ b) ∈ H := by rw [eq]; exact (e ⟨q,hq⟩).property
  have nz (a : G) (ha : good a) : φ (p (lift a)) ≠ 0 := by
    intro h
    apply out a ha
    rw [h]
    exact (H.comap P).zero_mem
  have away (a : G) (ha : good a) : φ (p (lift a)) + φ b ≠ 0 := by
    intro h
    apply out a ha
    rw [eq_neg_of_add_eq_zero_left h]
    exact (H.comap P).neg_mem (show φ b ∈ H.comap P from hc)
  obtain ⟨bx,by₀,separate⟩ := rankArchTorusXYBound prime (M₀.map σ) W Z h1 h2 h3 h4 h6 hw hflow
    H e he P inj σ x y hx hy (φ b) mark hc π good cop mem out
  have law := rankArchTorusLabelLaw d π β a (nz a ha) M₀ b₀ law₀ prime σ g₃ Λ ex ey zero dz
    hf₂ hf₃ pos cop card W Z h1 h2 h3 h4 h6 hw hflow hg₂ hg₃ C₀ u₀ aff d1 d2 d3 P inj U label hb hx hy
  exact rankArchTorusVectorPeriod D φ b p κ S hs ψ proj ker lift good R sec d realize σ mark nz away
    β expV i hi secV h kernel chart read Λ ex ey zero dz g₃ hf₂ hf₃ prime (M₀.map σ) W Z
    h1 h2 h3 h4 h6 hw hflow hg₂ hg₃ bx by₀ bb a ha hra hz ht hq nz₀ nq hR hRb
    H e he P inj ez eq hx hy value law separate v
#print axioms rankArchTorusModelPeriod
end Q484.Height
