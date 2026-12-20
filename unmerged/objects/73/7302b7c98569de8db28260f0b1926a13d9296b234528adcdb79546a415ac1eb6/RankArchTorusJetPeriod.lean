import Q484.HeightFull.RankArchTorusDiskPeriod
import Q484.HeightFull.RankArchTorusJetPair
open scoped Classical
open Q484.Crystal
namespace Q484.Height
open Q484.HeightFull MarkedProjection MarkedUnit Q484.HeightDisk
open Q484.HeightComplex Q484.HeightGrid PowerSeries NormedSpace
set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency true
variable {B A F T L G : Type} [AddCommGroup B] [AddCommGroup A]
  [NormedField F] [CharZero F] [AddCommGroup T] [NontriviallyNormedField L] [CharZero L]
  [CompleteSpace L] [IsUltrametricDist L] [AddCommGroup G]

attribute [local instance] MarkedArchSigmaData.group
theorem rankArchTorusJetPeriod (D : SigmaExtension A F) (φ : B →+ A) (b : B)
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
    (σ : F →+* L) (mark : φ b ≠ 0) (nz : ∀ a, good a → φ (p (lift a)) ≠ 0)
    (away : ∀ a, good a → φ (p (lift a)) + φ b ≠ 0)
    (r u : Subtype good → ℂ) (β : G → F)
    (pr : ∀ a, d.proj (r a) = d.emb (φ (p (lift a.val))))
    (coord : ∀ a : Subtype good, f (β a.val) = u a - d.ζ (r a))
    (add : ∀ a c (ha : good a) (hc : good c) (hac : good (a+c)), ∃ w,
      r ⟨a+c,hac⟩ = r ⟨a,ha⟩ + r ⟨c,hc⟩ + d.Λ w ∧
      u ⟨a+c,hac⟩ = u ⟨a,ha⟩ + u ⟨c,hc⟩ + d.quasi w)
    (Λ : PeriodPair) (ex : d.X = Λ.weierstrassP) (ey : d.Y = Λ.derivWeierstrassP)
    (zero : ∀ w ∈ Λ.lattice, S₀ w = 0)
    (dz : ∀ w, S₀ w ≠ 0 → HasDerivAt d.ζ (-Λ.weierstrassP w) w)
    (g₃ : F) (hf₂ : f g₂ = Λ.g₂) (hf₃ : f g₃ = Λ.g₃)
    (prime : ℕ) [hp : Fact prime.Prime] [NormedAlgebra ℚ_[prime] L]
    (E : WeierstrassCurve L) [E.IsElliptic] (W Z : PowerSeries L)
    (h1 : ‖E.a₁‖ ≤ 1) (h2 : ‖E.a₂‖ ≤ 1) (h3 : ‖E.a₃‖ ≤ 1)
    (h4 : ‖E.a₄‖ ≤ 1) (h6 : ‖E.a₆‖ ≤ 1)
    (hw : LongWEquation E W)
    (hflow : derivative (X*Z) = PowerSeries.subst (X*Z) (longField E W))
    (hg₂ : σ g₂ = E.c₄/12) (hg₃ : σ g₃ = E.c₆/216)
    (bx : ∀ a, good a → ‖σ (x (φ (p (lift a))))‖ ≤ (prime:ℝ)^2)
    (by₀ : ∀ a, good a → ‖σ (y (φ (p (lift a))))‖ ≤ (prime:ℝ)^2)
    (bb : ∀ a, good a → ‖σ (β a)‖ ≤ (prime:ℝ)^2)
    (a : G) (ha : good a) (hra : good (R+a))
    {z t q : L}
    (hz : ‖z‖ ≤ ((prime:ℝ)^6)⁻¹) (ht : ‖t‖ ≤ ((prime:ℝ)^6)⁻¹) (hq : ‖q‖ ≤ ((prime:ℝ)^6)⁻¹)
    (nz₀ : z ≠ 0) (nq : q ≠ 0) 
    (hR : φ (p (lift R)) ≠ 0) (hRb : φ (p (lift R)) + φ b ≠ 0)
    (H : AddSubgroup E.toAffine.Point) (e : parameterDisk prime L ≃+ H)
    (he : ∀ q : parameterDisk prime L, (e q).val = longGroupPoint E W Z q.val)
    (P : A →+ E.toAffine.Point) (inj : Function.Injective P)
    (ez : P (φ (p (lift R))) = (e ⟨z,hz⟩).val) (eq : P (φ b) = (e ⟨q,hq⟩).val)
    (hx : ∀ u, u ≠ 0 → σ (x u) = affineCoords E.toAffine (P u) false + E.b₂/12)
    (hy : ∀ u, u ≠ 0 → σ (y u) = 2*affineCoords E.toAffine (P u) true +
      E.a₁*affineCoords E.toAffine (P u) false + E.a₃)
    (hb : σ (β (R+a)) = σ (β a) + t - longL E W Z z -
      longDiskSlope E (P (φ (p (lift a)))) (longGroupPoint E W Z z))
    (law : ∀ r v : L, ‖r‖ ≤ ((prime:ℝ)^6)⁻¹ →
      let Y := P (φ (p (lift a))) + longGroupPoint E W Z r
      jetShift (initialX (σ (x (φ (p (lift a))))) (σ (y (φ (p (lift a))))) (σ (β a)) (σ g₂)) r 0 =
        affineCoords E.toAffine Y false + E.b₂/12 ∧
      jetShift (initialY (σ (x (φ (p (lift a))))) (σ (y (φ (p (lift a))))) (σ (β a)) (σ g₂)) r 0 =
        2*affineCoords E.toAffine Y true + E.a₁*affineCoords E.toAffine Y false + E.a₃ ∧
      jetShiftB (initialB (σ (x (φ (p (lift a))))) (σ (y (φ (p (lift a))))) (σ (β a)) (σ g₂)) r v 0 =
        σ (β a) + v - longL E W Z r - longDiskSlope E (P (φ (p (lift a)))) (longGroupPoint E W Z r))
    (separate : ∀ i, good i → x (φ (p (lift i))) ≠ x (φ b)) (v : L) :
    let s := -2*x (φ b)/y (φ b)
    let M := longX W⁻¹ Z E.b₂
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
  have hz' : P (π R) = longGroupPoint E W Z z := ez.trans (he ⟨z,hz⟩)
  have spec := initial_spec (σ (x (π a))) (σ (y (π a))) (σ (β a)) (σ g₂)
  have pair := rankArchTorusJetPair prime E W Z σ g₂ x y π β R a P (P (π a)) z t q hz hq rfl hz' (nz _ hra) hx hy hb law
  exact rankArchTorusDiskPeriod D φ b p κ S hs ψ proj ker lift good R sec d realize σ mark nz away r u β pr coord add Λ ex ey zero dz g₃ hf₂ hf₃ prime E W Z h1 h2 h3 h4 h6 hw hflow hg₂ hg₃ bx by₀ bb a ha hra spec.1 spec.2.1 spec.2.2.1 spec.2.2.2 pair.1 pair.2.1 pair.2.2.1 hz ht hq nz₀ nq hR hRb H e he P inj ez eq hx hy pair.2.2.2 separate v
#print axioms rankArchTorusJetPeriod
end Q484.Height
