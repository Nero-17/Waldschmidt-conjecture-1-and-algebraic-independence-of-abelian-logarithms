import Q484.SignedFull.DirectPsiWindowTorus
import Q484.HeightFull.RankArchTorusJetPeriod
import Q484.HeightFull.RankArchTorusAxis
namespace Q484.Signed.Direct
open Q484.Height Q484.HeightFull Q484.Height.MarkedProjection Q484.Height.MarkedUnit Q484.HeightDisk
open Q484.HeightComplex Q484.HeightGrid PowerSeries NormedSpace Q484.Crystal Q484.Upper
open Q484.Local Q484.JointCrystal Q484.Height.ComplexFactor Q484.Height.SigmaPeriods
open scoped Classical
set_option maxHeartbeats 2200000
section
variable {I B A F L G K : Type} [LinearOrder I] [AddCommGroup B] [AddCommGroup A]
  [Field F] [NontriviallyNormedField L] [CharZero L]
  [CompleteSpace L] [IsUltrametricDist L] [AddCommGroup G]
  [Field K] [Algebra K F] [DecidableEq F]
  (C₁ : WeierstrassCurve.Affine K) (marks : ∀ i : I, upperMarks i → B)
  (φ₁ : B → WeierstrassCurve.Affine.Point (C₁.baseChange F))
  {T : ∀ i : I, upperMarks i → Type} [∀ i j, AddCommGroup (T i j)]
  (π : ∀ i j, T i j →+ B) (ker₀ : ∀ i j, (π i j).ker ≃+ Additive Fˣ)
  (s₀ : ∀ i j, B → T i j) (hs₀ : ∀ i j b, π i j (s₀ i j b) = b)
  (l : ∀ i j, G →+ T i j)

theorem rawWindowRho_axis {N : ℕ} (basis : killedBy N G ≃+ TorsionCoords I N)
    (roots : ZMod N ≃+ killedBy N (Additive Fˣ))
    (h : ∀ b (j : PairIndex I), l j.val.1 ⟨j.val.2,j.property⟩ (basis.symm (0,b)).val =
      ((ker₀ j.val.1 ⟨j.val.2,j.property⟩).symm (roots (b j)).val).val) :
    let rho := rawWindowRho C₁ marks φ₁ π ker₀ s₀ hs₀ (fun i j => l i j)
    ∀ b j a, rho j (a+(basis.symm (0,b)).val) = rho j a * ((roots (b j)).val.toMul : F) := by
  intro rho b j a
  exact rankArchTorusAxisParameter π ker₀ s₀ hs₀ l () a (basis.symm (0,b)).val
    (fun _ _ => 0) j.val.1 ⟨j.val.2,j.property⟩ (roots (b j)).val (h b j)
    C₁ (φ₁ (marks j.val.1 ⟨j.val.2,j.property⟩))

end
variable {I B A F L G K : Type} [LinearOrder I] [AddCommGroup B] [AddCommGroup A]
  [NormedField F] [NumberField F] [NontriviallyNormedField L] [CharZero L]
  [CompleteSpace L] [IsUltrametricDist L] [AddCommGroup G]
  [Field K] [Algebra K F] [DecidableEq F]
  (C₁ : WeierstrassCurve.Affine K) (marks : ∀ i : I, upperMarks i → B)
  (φ₁ : B → WeierstrassCurve.Affine.Point (C₁.baseChange F))
  {T : ∀ i : I, upperMarks i → Type} [∀ i j, AddCommGroup (T i j)]
  (π : ∀ i j, T i j →+ B) (ker₀ : ∀ i j, (π i j).ker ≃+ Additive Fˣ)
  (s₀ : ∀ i j, B → T i j) (hs₀ : ∀ i j b, π i j (s₀ i j b) = b)
  (l : ∀ i j, G →+ T i j)

attribute [local instance] MarkedArchSigmaData.group
theorem rawWindowRho_period (j : PairIndex I) (D : SigmaExtension A F) (φ : B →+ A)
    {H₀ : Type} [AddCommGroup H₀] (row : G →+ H₀) (R : G) :
    let i := j.val.1
    let k : upperMarks i := ⟨j.val.2,j.property⟩
    let b := marks i k
    let p := π i k
    let κ := ker₀ i k
    let S := s₀ i k
    let hs := hs₀ i k
    let lift := l i k
    let good := fun g => row g ≠ 0
    ∀ (ψ : T i k →+ D.Point (φ b))
    (proj : ∀ y, (ψ y).base = φ (p y))
    (ker : ∀ a, ψ (κ.symm a).val = ⟨0,a⟩)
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
    (separate : ∀ i, good i → x (φ (p (lift i))) ≠ x (φ b)) (gamma : L)
    (ex₀ : gridAffineX C₁ (φ₁ b) = x (φ b)) (ey₀ : gridAffineY C₁ (φ₁ b) = y (φ b)),
    let s := gridParameter C₁ (φ₁ b)
    let M := longX W⁻¹ Z E.b₂
    let V := fun i => hValue (initialH M (σ (x (φ (p (lift i))))) (σ (y (φ (p (lift i)))))
        (σ (β i)) (σ g₂)) q
    let w := σ s * ((z+q)*hValue (sigmaSeries M) (z+q)) /
        (z*hValue (sigmaSeries M) z*(q*hValue (sigmaSeries M) q))*NormedSpace.exp (-t*q)
    ∀ (base : σ (s * (markedCoordinate p κ S hs (lift R) : F)) / w = NormedSpace.exp gamma),
    let ρ := rawWindowRho C₁ marks φ₁ π ker₀ s₀ hs₀ (fun i j => l i j) j
    (∀ u, good u → σ (ρ u) / V u ≠ 0) ∧
    (∀ u t, good u → good t → good (u+t) →
      σ (ρ (u+t)) / V (u+t) = σ (ρ u) / V u * (σ (ρ t) / V t)) ∧
    ∃ u, good u ∧ σ (ρ (R+u)) / V (R+u) = NormedSpace.exp gamma * (σ (ρ u) / V u) := by
  intro i k b p κ S hs lift good ψ proj ker sec f g₂ x y S₀ lg d realize σ mark nz away r u β pr coord add Λ ex ey zero dz g₃ hf₂ hf₃ prime hp inst E _ W Z h1 h2 h3 h4 h6 hw hflow hg₂ hg₃ bx by₀ bb a ha hra z t q hz ht hq nz₀ nq hR hRb H e he P inj ez eq hx hy hb law separate gamma ex₀ ey₀
  have hs' : gridParameter C₁ (φ₁ b) = -2*x (φ b)/y (φ b) := by rw [gridParameter,ex₀,ey₀]
  have core := rankArchTorusJetPeriod D φ b p κ S hs ψ proj ker lift good R sec d realize σ mark nz away r u β pr coord add Λ ex ey zero dz g₃ hf₂ hf₃ prime E W Z h1 h2 h3 h4 h6 hw hflow hg₂ hg₃ bx by₀ bb a ha hra hz ht hq nz₀ nq hR hRb H e he P inj ez eq hx hy hb law separate (NormedSpace.exp gamma)
  rw [← hs'] at core
  exact core
#print axioms rawWindowRho_axis
#print axioms rawWindowRho_period
end Q484.Signed.Direct
