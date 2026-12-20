import Q484.HeightFull.RankArchGeneratedJoinPlaces
import Q484.HeightFull.ChosenTowerPlaceLift
import Q484.HeightFull.RankStopActualPlace
import Q484.HeightFull.RankArchGeneratedGamma
import Q484.HeightComplex.RankArchPlaneFlow
import Q484.HeightDisk.ModelUnique
import Q484.HeightFull.RankArchGeneratedBaseSite
import Q484.HeightGrid.Shear
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj Classical
namespace Q484.HeightFull
open Q484.Height Q484.Geometry Q484.Readout Q484.Height.IntegralTorus
open Q484.Projection.ProjectiveChart Q484.JointCrystal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
variable {K L : Type} [Field K] [Field L] [Algebra K L] [Algebra K ℂ]
  {C : AbelianVariety K} {T : Over (Spec (.of K))} [GrpObj T] [IsCommMonObj T]
  {π : T ⟶ C.variety} [IsMonHom π]
  [GrpObj (Q484.Mixed.schemeTorus K Unit)]
  {e : C.variety.left ⟶ space (Fin 3) K} {r : C.pointsOver ℂ}


local notation "O" => Over.mk (𝟙 (Spec (CommRingCat.of K)))

open Q484.Height.MarkedUnit

open Q484.AddChange
open NumberField IsDedekindDomain Q484.Division Q484.CompareFull.Split
open Q484.HeightGrid NormedSpace Q484.HeightDisk Q484.Signed.Direct
open Q484.AddGraph Q484.Curve Q484.Main Q484.Local
theorem rankArchGeneratedActualPlaces [NumberField K] [IsClosedImmersion e]
    {F : Type} [Field F] [NumberField F] [Algebra K F] [Algebra F L] [IsScalarTower K F L]
    (g₂ g₃ : K) [(markedShort g₂ g₃).IsElliptic]
    (φ₀ : C.points →+ (markedShort g₂ g₃).Point) (inj₀ : Function.Injective φ₀)
    (compat₀ : ∀ z x y h, φ₀ z = .some x y h →
      ∃ hy : (markedSelfEquiv C.variety z).toMul.left (⊥ : PrimeSpectrum K) ∈ e ⁻¹ᵁ U K 2,
        pivotRatios e 2 (markedSelfEquiv C.variety z) hy = ![x,y,1])
    (φ : C.pointsOver F ≃+ ((markedShort g₂ g₃).baseChange F).Point)
    (compat : ∀ z x y h, φ z = .some x y h →
        ∃ hy : z.toMul.left (⊥ : PrimeSpectrum F) ∈ e ⁻¹ᵁ U K 2, pivotRatios e 2 z hy = ![x,y,1])
    {I A : Type} [LinearOrder I] [AddCommGroup A]
    (sur : Function.Surjective φ₀) (Q : I → (markedShort g₂ g₃).Point) (sK : PairIndex I → ℚˣ)
    (hS : ∀ j, (orbitUnitCast K (sK j) : K) = -2 * markedX (Q j.val.2) / markedY (Q j.val.2))
    {G : Over (Spec (.of K))} [GrpObj G] [IsCommMonObj G]
    {T₁ : PairIndex I → Over (Spec (.of K))} [∀ j, GrpObj (T₁ j)] [∀ j, IsCommMonObj (T₁ j)]
    (π₁ : ∀ j, T₁ j ⟶ C.variety) [∀ j, IsMonHom (π₁ j)]
    (pr : ∀ j, G ⟶ T₁ j) [∀ j, IsMonHom (pr j)] (Rstar : schemePoints G O)
    (m : ∀ j, ActionMilneModel (C:=C) (π₁ j) e (restrictPoints C.variety (fieldPointArrow K ℂ)
      (Function.surjInv sur (Q j.val.2))))
    (p : ∀ j, fieldRows (T₁ j) F →+ C.pointsOver F) (κ : ∀ j, (p j).ker ≃+ Additive Fˣ)
    (S : ∀ j, C.pointsOver F → fieldRows (T₁ j) F) (hs : ∀ j b, p j (S j b) = b)
    (coord : ∀ j, fieldRows (T₁ j) L → L)
    (axis : ∀ j y (t : Lˣ), coord j (y + Additive.ofMul (unitPoint K L Unit
      (fun _ => Additive.ofMul t) ≫ (m j).inc)) = coord j y * (t : L))
    (ker : ∀ j t, ((κ j).symm t).val = Additive.ofMul (unitPoint K F Unit (fun _ => t) ≫ (m j).inc))
    (sectionAt : ∀ j (w : Over.mk (fieldSpecMap K L) ⟶ vectorOpen C (m j).Uₐ),
      w ≫ vectorOpenMap C (m j).Uₐ = fieldPointArrow K L ≫ (Function.surjInv sur (Q j.val.1)).toMul →
      coord j (Additive.ofMul (w ≫ actionMilneSection (m j))) = algebraMap K L (orbitUnitCast K (sK j) : K))
    (hx : ∀ j, p j (mapFieldPoints (pr j) (restrictPoints G (fieldPointArrow K F) Rstar)) =
      C.extend F (Function.surjInv sur (Q j.val.1)))
    (chart : ∀ j y, y ≠ 0 → y ≠ -C.extend F (Function.surjInv sur (Q j.val.2)) → ∀ (u : Over.mk (fieldSpecMap K F) ⟶ vectorOpen C (m j).Uₐ),
        u ≫ vectorOpenMap C (m j).Uₐ = y.toMul → S j y = Additive.ofMul (u ≫ actionMilneSection (m j)))
    (ind : LinearIndependent ℤ Q)
    {l : ℕ} [Fact l.Prime] {E : Type} [NontriviallyNormedField E]
    [NormedAlgebra ℚ_[l] E] [CharZero E] [CompleteSpace E]

    (D : WeierstrassCurve.Affine ℤ) (W T₀ short : PowerSeries ℚ_[l])
    (hw : LongWEquation (WeierstrassCurve.map D (Int.castRingHom ℚ_[l])) W)
    (hflow : PowerSeries.derivative (PowerSeries.X*T₀) = PowerSeries.subst (PowerSeries.X*T₀)
      (longField (WeierstrassCurve.map D (Int.castRingHom ℚ_[l])) W))
    (hX : longX W⁻¹ T₀ (WeierstrassCurve.map D (Int.castRingHom ℚ_[l])).b₂ =
      1 + PowerSeries.X^2 * short)
    (P : I → A) (q t : A → ℚ_[l])
    (small : ∀ i, ‖q (P i)‖ ≤ ((l:ℝ)^6)⁻¹)
    (ht : ∀ j, ‖orbitTq P q t j‖ ≤ twistRadius l)
    (logp : ℚ_[l] → ℚ_[l]) (dRatio : PairIndex I → ℚ_[l]) (rad : ℝ)
    (hg : ∀ j, ‖logp (dRatio j / orbitΘ P q (bernardiSum short) j) + orbitTq P q t j‖ < rad)
    (hr : rad < (l:ℝ)^(-(1:ℝ)/((l:ℝ)-1)))

    [IsUltrametricDist E] {place : Ideal (𝓞 K)} [place.IsMaximal]
    [place.LiesOver (Ideal.span {(l : ℤ)})]
    (W₁ T₁ : PowerSeries ℚ)
    (hw₁ : LongWEquation (WeierstrassCurve.map D (Int.castRingHom ℚ)) W₁)
    (flow₁ : PowerSeries.derivative (PowerSeries.X*T₁) = PowerSeries.subst (PowerSeries.X*T₁)
      (longField (WeierstrassCurve.map D (Int.castRingHom ℚ)) W₁))
    (t₀ : I → ℚ_[l]) (htm : ∀ i, t (P i) = t₀ i)
    (σL : ↥(primesOverFinset place (𝓞 F)) → L →+* E)
    (hplace : ∀ v, markedPlace ((σL v).comp (algebraMap F L)) = v.val)
    (base : ∀ v j, σL v (coord j (mapFieldPoints (pr j) (restrictPoints G (fieldPointArrow K L) Rstar))) /
      algebraMap ℚ_[l] E (((sK j : ℚ) : ℚ_[l]) * orbitΘ P q (bernardiSum short) j * exp (-orbitTq P q t j)) =
      algebraMap ℚ_[l] E (exp (logp (dRatio j / orbitΘ P q (bernardiSum short) j) + orbitTq P q t j))) :
    ∀ v : ↥(primesOverFinset place (𝓞 F)), ∃ ρ₁ : receiveField F l place v →+* E, (∀ a, ‖ρ₁ a‖ = ‖a‖) ∧
    let f := algebraMap ℚ_[l] E
    let σ := ρ₁.comp (algebraMap F (receiveField F l place v))
    let M₀ := WeierstrassCurve.map D (Int.castRingHom F)
    let M := longX (PowerSeries.map (algebraMap ℚ E) W₁)⁻¹ (PowerSeries.map (algebraMap ℚ E) T₁) (M₀.map σ).b₂
    let b := fun i => C.extend F (Function.surjInv sur (Q i))
    let scale := fun i => -2 * markedX (φ (b i)) / markedY (φ (b i))
    let R := restrictPoints G (fieldPointArrow K F) Rstar
    let ρ := fun j : PairIndex I => scale j.val.2 *
      (markedCoordinate (p j) (κ j) (S j) (hs j) (mapFieldPoints (pr j) R) : F)
    let z := fun i => f (q (P i))
    let gamma := fun j => f (logp (dRatio j / orbitΘ P q (bernardiSum short) j) + orbitTq P q t j)
    (∀ j, ‖gamma j‖ < (l:ℝ)^(-(1:ℝ)/((l:ℝ)-1))) ∧
    ∀ j : PairIndex I, let x := z j.val.1
                       let w := z j.val.2
                       σ (ρ j) / (σ (scale j.val.2) * ((x+w)*hValue (sigmaSeries M) (x+w)) /
                         (x*hValue (sigmaSeries M) x*(w*hValue (sigmaSeries M) w)) *
                         exp (-f (t₀ j.val.1)*w)) = exp (gamma j) := by


  have hn : ‖(l : E)‖ = (l : ℝ)⁻¹ := by
    rw [← map_natCast (algebraMap ℚ_[l] E) l, norm_algebraMap', Padic.norm_p]
  obtain ⟨lift,norm,agree⟩ := chosenTowerPlaceLift F l place
    (fun v => (σL v).comp (algebraMap F L)) hn hplace
  intro v
  have hσ : (σL v).comp (algebraMap F L) =
      (lift v).comp (algebraMap F (receiveField F l place v)) :=
    RingHom.ext (fun a => (agree v a).symm)
  exact rankArchGeneratedJoinPlaces (e:=e) g₂ g₃ φ₀ inj₀ compat₀ φ compat sur Q sK hS
    π₁ pr Rstar m p κ S hs coord axis ker sectionAt hx chart ind (σL v) D W T₀ short hw hflow
    hX P q t small ht logp dRatio rad hg hr (lift v) (norm v) hσ W₁ T₁ hw₁ flow₁ t₀ htm (base v)
#print axioms rankArchGeneratedActualPlaces
end Q484.HeightFull
