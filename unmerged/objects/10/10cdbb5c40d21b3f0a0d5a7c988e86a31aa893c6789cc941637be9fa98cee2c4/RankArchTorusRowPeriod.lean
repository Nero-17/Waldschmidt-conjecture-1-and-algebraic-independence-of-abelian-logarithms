import Q484.HeightFull.RankArchTorusDataPeriod
import Q484.HeightFull.OrbitCoverCenterLines
import Q484.HeightFull.RankArchTorusRow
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
theorem rankArchTorusRowPeriod (D : SigmaExtension A F) (φ : B ≃+ A) (b : B)
    (p : T →+ B) (κ : p.ker ≃+ Additive Fˣ) (S : B → T) (hs : ∀ c, p (S c) = c)
    (ψ : T →+ D.Point (φ b))
    (proj : ∀ y, (ψ y).base = φ (p y))
    (ker : ∀ a, ψ (κ.symm a).val = ⟨0,a⟩)
    (lift : G →+ T) (good : G → Prop) (R : G)
    (sec : ∀ u, φ u ≠ 0 → φ u + φ b ≠ 0 →
      ψ (S u) = D.zeroSection (φ b) (φ u))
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
    (coords : killedBy N B ≃+ ZMod N × ZMod N)
    (b₀ : M₀.toAffine.Point → F)
    (law₀ : JetModelSlopeLaw M₀ M₀ (AddEquiv.refl (killedBy N M₀.toAffine.Point)) b₀)
    (C₀ : WeierstrassCurve.Affine ℂ) (u₀ : ℂ →+ C₀.Point)
    (aff : ∀ w, S₀ w ≠ 0 → ∃ he, u₀ w = WeierstrassCurve.Affine.Point.some
      (Λ.weierstrassP w) (Λ.derivWeierstrassP w/2) he)
    (d1 : C₀.a₁ = 0) (d2 : C₀.a₂ = 0) (d3 : C₀.a₃ = 0)
    (θ : B ≃+ M₀.toAffine.Point)
    (onto : Function.Surjective (torsionProjection N (p.comp lift)))
    (size : Nat.card {a : (M₀.map σ).toAffine.Point // N • a = 0} = N^2)
    (label : ∀ u, P (φ u) = jetPointMap M₀ σ (θ u))
    (hb : ∀ r, N • r = 0 → θ (p (lift r)) ≠ 0 → β r = b₀ (θ (p (lift r))))
    (kill : N • a = 0)
    (div : ∀ r : G, ∃ m : ℤ, N • r = m • R)
    (axis : ∀ r w, φ (p (lift r)) = 0 ∨ φ (p (lift w)) = 0 ∨
        φ (p (lift r)) + φ (p (lift w)) = 0 → β (r+w) = β r + β w)
    (out : ∀ i, good i → rankArchTorusRow (p.comp lift) (H.comap (P.comp φ.toAddMonoidHom)) i ≠ 0) (v : L) :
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
  let π₀ := θ.toAddMonoidHom.comp (p.comp lift)
  have sur : Function.Surjective (torsionProjection N π₀) := by
    intro t
    obtain ⟨a,ha⟩ := onto ((centerRestrict N θ).symm t)
    exact ⟨a,(congrArg (centerRestrict N θ) ha).trans ((centerRestrict N θ).apply_symm_apply t)⟩
  have outside (r : G) (hr : good r) : φ (p (lift r)) ∉ H.comap P := by
    intro hm
    exact out r hr ((rankArchTorusRow_zero _ _ _).mpr hm)
  have sc (r : G) (hr : good r ∨ r = R) :
      ψ (S (p (lift r))) = D.zeroSection (φ b) (φ (p (lift r))) := by
    rcases hr with hr|rfl
    · apply sec
      · intro heq
        apply outside _ hr
        rw [heq]
        exact (H.comap P).zero_mem
      · intro heq
        apply outside _ hr
        rw [eq_neg_of_add_eq_zero_left heq]
        apply (H.comap P).neg_mem
        change P (φ b) ∈ H
        rw [eq]
        exact (e ⟨q,hq⟩).property
    · exact sec _ hR hRb
  exact rankArchTorusDataPeriod D φ.toAddMonoidHom b p κ S hs ψ proj ker lift good R sc d realize
    σ mark β expV i hi secV h kernel chart read Λ ex ey zero dz g₃ hf₂ hf₃ prime M₀ W Z
    h1 h2 h3 h4 h6 hw hflow hg₂ hg₃ a ha hra hz ht hq nz₀ nq hR hRb
    H e he P inj ez eq hx hy value pos cop ((centerRestrict N θ).symm.trans coords) b₀ law₀
    C₀ u₀ aff d1 d2 d3 π₀ sur size (fun r => label (p (lift r))) hb kill div axis outside v
#print axioms rankArchTorusRowPeriod
end Q484.Height
