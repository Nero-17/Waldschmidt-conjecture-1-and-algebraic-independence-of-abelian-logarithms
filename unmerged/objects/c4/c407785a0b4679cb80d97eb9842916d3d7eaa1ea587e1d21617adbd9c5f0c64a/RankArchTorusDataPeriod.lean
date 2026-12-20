import Q484.HeightFull.RankArchTorusModelPeriod
import Q484.HeightFull.RankArchVectorDataBeta
import Q484.HeightFull.RankArchVectorAdd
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
theorem rankArchTorusDataPeriod (D : SigmaExtension A F) (φ : B →+ A) (b : B)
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
    (coords : killedBy N M₀.toAffine.Point ≃+ ZMod N × ZMod N)
    (b₀ : M₀.toAffine.Point → F)
    (law₀ : JetModelSlopeLaw M₀ M₀ (AddEquiv.refl (killedBy N M₀.toAffine.Point)) b₀)
    (C₀ : WeierstrassCurve.Affine ℂ) (u₀ : ℂ →+ C₀.Point)
    (aff : ∀ w, S₀ w ≠ 0 → ∃ he, u₀ w = WeierstrassCurve.Affine.Point.some
      (Λ.weierstrassP w) (Λ.derivWeierstrassP w/2) he)
    (d1 : C₀.a₁ = 0) (d2 : C₀.a₂ = 0) (d3 : C₀.a₃ = 0)
    (π₀ : G →+ M₀.toAffine.Point)
    (onto : Function.Surjective (torsionProjection N π₀))
    (size : Nat.card {a : (M₀.map σ).toAffine.Point // N • a = 0} = N^2)
    (label : ∀ r, P (φ (p (lift r))) = jetPointMap M₀ σ (π₀ r))
    (hb : ∀ r, N • r = 0 → π₀ r ≠ 0 → β r = b₀ (π₀ r))
    (kill : N • a = 0)
    (div : ∀ r : G, ∃ m : ℤ, N • r = m • R)
    (axis : ∀ r w, φ (p (lift r)) = 0 ∨ φ (p (lift w)) = 0 ∨
        φ (p (lift r)) + φ (p (lift w)) = 0 → β (r+w) = β r + β w)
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
  letI : NeZero N := ⟨pos.ne'⟩
  have card : Nat.card (killedBy N M₀.toAffine.Point) = N^2 := by
    rw [Nat.card_congr coords.toEquiv,Nat.card_prod,Nat.card_eq_fintype_card,ZMod.card,pow_two]
  have mem (r : G) (_ : good r) : r ∈ rankArchDiskSubgroup π (H.comap P) N := by
    obtain ⟨m,hm⟩ := div r
    rw [rankArchDisk_mem,← map_nsmul,hm,map_zsmul]
    exact (H.comap P).zsmul_mem (show P (φ (p (lift R))) ∈ H by rw [ez]; exact (e ⟨z,hz⟩).property) m
  have na : π₀ a ≠ 0 := by
    intro h
    apply out a ha
    change P (φ (p (lift a))) ∈ H
    rw [label,h,map_zero]
    exact H.zero_mem
  have add := rankArchVectorAdd d π β expV i hi secV h chart read σ (M₀.map σ) P hg₂ hx hy
  have ax (r w : G) (hw : P (π r) = 0 ∨ P (π w) = 0 ∨ P (π r) + P (π w) = 0) :
      σ (β (r+w)) = σ (β r) + σ (β w) := by
    rw [← map_add,axis r w]
    change π r = 0 ∨ π w = 0 ∨ π r + π w = 0
    simpa only [← map_add P,map_eq_zero_iff P inj] using hw
  have small : ‖σ (β R) + longL (M₀.map σ) W Z z‖ ≤ ((prime:ℝ)^6)⁻¹ := by
    rw [value,sub_add_cancel]
    exact ht
  have bb := rankArchVectorDataBeta d M₀ b₀ law₀ prime σ g₃ Λ ex ey zero dz hf₂ hf₃ pos cop coords
    W Z h1 h2 h3 h4 h6 hw hflow hg₂ hg₃ C₀ u₀ aff d1 d2 d3 H e he (P.comp π) (σ ∘ β)
    add ax (AddMonoidHom.id G) π₀ onto size P π label (fun _ => rfl) hx hy
    (fun r kr nr => congrArg σ (hb r kr nr)) R div ⟨z,hz⟩ ez small good out
  exact rankArchTorusModelPeriod D φ b p κ S hs ψ proj ker lift good R sec d realize σ mark
    β expV i hi secV h kernel chart read Λ ex ey zero dz g₃ hf₂ hf₃ prime M₀ W Z
    h1 h2 h3 h4 h6 hw hflow hg₂ hg₃ bb a ha hra hz ht hq nz₀ nq hR hRb
    H e he P inj ez eq hx hy value pos cop card b₀ law₀ C₀ u₀ aff d1 d2 d3
    ⟨π₀ a,by change N • π₀ a = 0; rw [← map_nsmul,kill,map_zero]⟩ (label a) (hb a kill na) mem out v
#print axioms rankArchTorusDataPeriod
end Q484.Height
