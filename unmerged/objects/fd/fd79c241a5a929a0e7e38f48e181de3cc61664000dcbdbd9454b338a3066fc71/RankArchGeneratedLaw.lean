import Q484.HeightFull.RankArchTorusRowPeriodLift
import Q484.HeightFull.RankArchGeneratedSample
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
theorem rankArchGeneratedLaw (D : SigmaExtension A F) (φ : B ≃+ A) (b : B)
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
    {f : F →+* ℂ} {g₂ : F} {x y : A → F} {S₀ : ℂ → ℂ} {lg : A → ℂ}
    (d : MarkedArchSigmaData f g₂ x y S₀ lg)
    (realize : ∀ a b c, f ((D.μ a b c).toMul : F) = sigmaMultiply S₀ (lg a) (lg b) (lg c))
    (σ : F →+* L) (mark : φ b ≠ 0)
    (β : U → F) {V : Type} [AddCommGroup V]
    (expV : (ℂ × ℂ) →+ V) (i : ℂ →+ V) (hi : Function.Injective i)
    (secV : d.C → V) (h : U →+ V)
    (kernel : ∀ z w, expV (z,w) = 0 ↔ ∃ v, d.Λ v = z ∧ d.quasi v = w)
    (chart : ∀ z b, d.proj z ≠ 0 → expV (z,b + d.ζ z) = secV (d.proj z) + i b)
    (read : ∀ g, φ (π row g.val) ≠ 0 → h g = secV (d.emb (φ (π row g.val))) + i (f (β g)))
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
    (a : U) (kill : N • a = 0)
    {z t q : L}
    (hz : ‖z‖ ≤ ((prime:ℝ)^6)⁻¹) (ht : ‖t‖ ≤ ((prime:ℝ)^6)⁻¹) (hq : ‖q‖ ≤ ((prime:ℝ)^6)⁻¹)
    (nz₀ : z ≠ 0) (nq : q ≠ 0) 
    (hR : φ (π row R.val) ≠ 0) (hRb : φ (π row R.val) + φ b ≠ 0)
    (H : AddSubgroup (M₀.map σ).toAffine.Point) (e : parameterDisk prime L ≃+ H)
    (he : ∀ q : parameterDisk prime L, (e q).val = longGroupPoint (M₀.map σ) W Z q.val)
    (P : A →+ (M₀.map σ).toAffine.Point) (inj : Function.Injective P)
    (ez : P (φ (π row R.val)) = (e ⟨z,hz⟩).val) (eq : P (φ b) = (e ⟨q,hq⟩).val)
    (hx : ∀ u, u ≠ 0 → σ (x u) = affineCoords (M₀.map σ).toAffine (P u) false + (M₀.map σ).b₂/12)
    (hy : ∀ u, u ≠ 0 → σ (y u) = 2*affineCoords (M₀.map σ).toAffine (P u) true +
      (M₀.map σ).a₁*affineCoords (M₀.map σ).toAffine (P u) false + (M₀.map σ).a₃)
    (value : σ (β R) = t - longL (M₀.map σ) W Z z)
    (pos : 0 < N) (cop : ¬ prime ∣ N)
    (b₀ : M₀.toAffine.Point → F)
    (law₀ : JetModelSlopeLaw M₀ M₀ (AddEquiv.refl (killedBy N M₀.toAffine.Point)) b₀)
    (C₀ : WeierstrassCurve.Affine ℂ) (u₀ : ℂ →+ C₀.Point)
    (aff : ∀ w, S₀ w ≠ 0 → ∃ he, u₀ w = WeierstrassCurve.Affine.Point.some
      (Λ.weierstrassP w) (Λ.derivWeierstrassP w/2) he)
    (d1 : C₀.a₁ = 0) (d2 : C₀.a₂ = 0) (d3 : C₀.a₃ = 0)
    (θ : B ≃+ M₀.toAffine.Point)
    (size : Nat.card {a : (M₀.map σ).toAffine.Point // N • a = 0} = N^2)
    (label : ∀ u, P (φ u) = jetPointMap M₀ σ (θ u))
    (hb : ∀ r, N • r = 0 → θ (π row r.val) ≠ 0 → β r = b₀ (θ (π row r.val)))
    (div : ∀ r : U, ∃ m : ℤ, N • r.val = m • R.val)
    (axis : ∀ r w, φ (π row r.val) = 0 ∨ φ (π row w.val) = 0 ∨
        φ (π row r.val) + φ (π row w.val) = 0 → β (r+w) = β r + β w)
    (v : L) :
    let good := fun u : U => rankArchTorusRow (π row) (H.comap (P.comp φ.toAddMonoidHom)) u.val ≠ 0
    ∀ (_ : good a) (_ : good (R+a)),
    let s := -2*x (φ b)/y (φ b)
    let M := longX W⁻¹ Z (M₀.map σ).b₂
    let V := fun i : U => hValue (initialH M (σ (x (φ (π row i.val)))) (σ (y (φ (π row i.val))))
        (σ (β i)) (σ g₂)) q
    let w := σ s * ((z+q)*hValue (sigmaSeries M) (z+q)) /
        (z*hValue (sigmaSeries M) z*(q*hValue (sigmaSeries M) q))*NormedSpace.exp (-t*q)
    ∀ (base : σ (s * (markedCoordinate p κ S hs (fT R.val) : F)) / w = v),
    let ρ := fun u : U => s * (markedCoordinate p κ S hs (fT u.val) : F)
    (∀ u, good u → σ (ρ u) / V u ≠ 0) ∧
    (∀ u t, good u → good t → good (u+t) →
      σ (ρ (u+t)) / V (u+t) = σ (ρ u) / V u * (σ (ρ t) / V t)) ∧
    ∃ u, good u ∧ σ (ρ (R+u)) / V (R+u) = v * (σ (ρ u) / V u) := by
  intro good ha hra
  let lift := fT.comp U.subtype
  have hπ : p.comp lift = (π row).comp U.subtype := AddMonoidHom.ext (fun x => pf x.val)
  have onto : Function.Surjective (torsionProjection N (p.comp lift)) := by
    rw [hπ]
    exact rankArchVectorLift U hT π coords basis hbetti row
  have div' (x : U) : ∃ m : ℤ, N • x = m • R := by
    obtain ⟨m,hm⟩ := div x
    exact ⟨m,Subtype.ext hm⟩
  have eqp (x : U) : p (lift x) = π row x.val := pf _
  have out (x : U) (hx : good x) :
      rankArchTorusRow (p.comp lift) (H.comap (P.comp φ.toAddMonoidHom)) x ≠ 0 := by
    rw [hπ]
    exact hx
  have r := rankArchTorusRowPeriodLift D φ b p κ S hs hμ lift good R d realize σ mark β expV
    i hi secV h kernel chart (by simpa only [eqp] using read) Λ ex ey zero dz g₃ hf₂ hf₃ prime M₀ W Z
    h1 h2 h3 h4 h6 hw hflow hg₂ hg₃ a ha hra hz ht hq nz₀ nq (by rwa [eqp]) (by rwa [eqp])
    H e he P inj (by rwa [eqp]) eq hx hy value pos cop coords b₀ law₀ C₀ u₀ aff d1 d2 d3
    θ onto size label (by simpa only [eqp] using hb) kill div' (by simpa only [eqp] using axis) out v
  simp only [eqp] at r
  exact r
#print axioms rankArchGeneratedLaw
end Q484.Height
