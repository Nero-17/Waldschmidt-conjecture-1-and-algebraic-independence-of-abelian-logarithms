import Q484.SignedOrders.StationPair
import Q484.SingleCrystal.CurvePhysicalInput
import Q484.SignedOrders.StationTrace
import Q484.SingleCrystal.WindowBernardi
import Q484.SignedOrders.Frobenius
import Q484.SingleCrystal.StationCyclic
namespace Q484.Signed
open Q484.Criterion Q484.Readout NumberField
open PowerSeries Module Filter Q484.JointCrystal Q484.Crystal Q484.Height
attribute [local instance] colFintype
open scoped Topology PowerSeries.WithPiTopology
local instance : Fact (0 < (1 : ℚ)) := ⟨one_pos⟩
open scoped Matrix Classical TensorProduct

set_option maxHeartbeats 24000000
set_option maxRecDepth 8192
universe uD uΓ uR uSha uK uL uM
variable (Wq : WeierstrassCurve.Affine ℚ) [Module.Finite ℤ Wq.Point]
local notation "MW" => (ℚ ⊗[ℤ] Wq.Point)
local notation "tors" => (Nat.card (Submodule.torsion ℤ Wq.Point))
local notation "rkMW" => (finrank ℤ Wq.Point)

local notation "Ix" => Fin (finrank ℚ MW)

def signedStationOrders (p : ℕ) [Fact p.Prime] (aₚ : ℤ)
    (D : Type uD) [AddCommGroup D] [Module (PowerSeries ℤ_[p]) D]
    (col : Fin 2 → D →ₗ[PowerSeries ℤ_[p]] PowerSeries ℤ_[p])
    {Γ : Type uΓ} {R : Type uR} {P : Type*} [Group Γ] [TopologicalSpace Γ] [AddCommGroup R]
    [DistribMulAction Γ R] [TopologicalSpace R] [IsTopologicalAddGroup R]
    [AddCommGroup P] (away : AddSubgroup (Γ → R)) (locInf : (Γ → R) → P)
    (hloc : ∀ a b, a ∈ signedCocycles Γ R → b ∈ signedCocycles Γ R →
      locInf (a + b) = locInf a + locInf b)
    (tate : D →+ P →+ AddCircle (1 : ℚ))
    (hz : ∀ m, locInf (signedCoboundary Γ R m) = 0)
    (σ : ∀ i, ↥(selmerSignedGroup away locInf tate (col i) hloc) ≃+
      ↥(selmerSignedGroup away locInf tate (col i) hloc))
    [∀ i, Module (PowerSeries ℤ_[p]) (KummerChar (selmerSignedGroup away locInf tate (col i) hloc))]
    (ξ : Fin 2 → PowerSeries ℤ_[p]) (Sha : Type uSha) [Nonempty Sha]
    (hp : 2 < p) (ha : (p : ℤ) ∣ aₚ)
    [Module (PowerSeries ℤ_[p]) (KummerChar (selmerStrictGroup away locInf hloc))]
    (perfect : Function.Surjective tate) (hr : 0 < rkMW) : Prop :=
    let S := selmerStrictGroup away locInf hloc
    let B := fun i => ↥(selmerSignedGroup away locInf tate (col i) hloc)
    let N := KummerChar S
    let inc := fun i => selmerStrictInclusion away locInf hloc tate (col i)
    let loc := fun i => selmerStrictLoc away locInf hloc tate (col i) hz
    ∀ {L F₀ W : Type} [Field L] [CharZero L] [IsAlgClosed L] [Field F₀] [CharZero F₀]
    [Algebra F₀ L] [Algebra.IsAlgebraic ℚ F₀] [IsScalarTower ℚ F₀ L]
    [AddCommGroup W] [Module L W] [TopologicalSpace L] [T2Space L]
    (s : Basis (Fin 2) L W) (v : W →ₗ[L] W) (ιp : ℚ_[p] →+* L),
    let φ := ιp.comp (algebraMap ℤ_[p] ℚ_[p])
    let F := (p : L)⁻¹ • v
    let K := ↥(matrixField F₀ (LinearMap.toMatrix s s F))
    let roots := signed_root_choice K L hp ha
    ∀ (V Z f : Fin 2 → PowerSeries L)
    (A : Matrix (Fin 2) (Fin 2) (PowerSeries L))
    {h g : PowerSeries ℤ_[p]} (e : ℕ)
    (decomp : ∀ j, acRootSeries (fun i => (roots i)⁻¹) Z j = f 0 * sprungColumns A roots 0 j + f 1 * sprungColumns A roots 1 j)
    {M : Type 0}
    [AddCommGroup M] [Module (PowerSeries ℤ_[p]) M] [Module.IsTorsionFree (PowerSeries ℤ_[p]) M]
    (rank : Module.rank (PowerSeries ℤ_[p]) M = 1) (κ : M)
    (restriction : M →ₗ[PowerSeries ℤ_[p]] D)
    (surj : ∀ i, Function.Surjective (col i))
    (pt : Function.Exact restriction
      ((kummerPull (relaxedLocalization away locInf hloc)).comp tate))
    [TopologicalSpace D] (reverseTate : ∀ χ : KummerChar D, Continuous χ → ∃ y : P, ∀ j, tate j y = χ j)
    (continuousCol : ∀ i, Continuous (col i))
    (htor : Module.IsTorsion (PowerSeries ℤ_[p]) N)
    (lenH : HasElementaryCharacteristic (M ⧸ (PowerSeries ℤ_[p]) ∙ κ) h)
    (lenG : HasElementaryCharacteristic N g)
    (coleman : ∀ i, PowerSeries.map φ (col i (restriction κ)) = C (φ ((p : ℤ_[p]) ^ e)) * f i)
    (fraction : ∀ j, acRootSeries (fun i => (roots i)⁻¹) V j * PowerSeries.map φ h =
      C (φ ((p : ℤ_[p]) ^ e)) * acRootSeries (fun i => (roots i)⁻¹) Z j * PowerSeries.map φ g)
    (Q : MW →ₗ[ℚ] L) (T : MW →ₗ[ℚ] MW →ₗ[ℚ] L) (hs : ∀ x y, T x y = T y x)
    ,
    let base := (mordell_basis_lifts Wq.Point).choose
    let points := (mordell_basis_lifts Wq.Point).choose_spec.choose
    let lifted := (mordell_basis_lifts Wq.Point).choose_spec.choose_spec
    let b := (mordell_basis Wq.Point base points lifted).choose
    let q := fun i => Q (b i)
    let H : Sym2 (Fin (finrank ℚ MW)) → L :=
      Sym2.lift ⟨fun i j => T (b i) (b j), fun _ _ => hs _ _⟩
    ∀ {Mcr : Type} [AddCommGroup Mcr] [Module L Mcr]
    (r : Basis (Fin 2) L Mcr) (eCmp : Mcr ≃ₗ[L] W) (fcr : Mcr →ₗ[L] Mcr)
    (comm : ∀ x, v (eCmp x) = eCmp (fcr x))
    (cyclic : fcr (r 0) = r 1)
    (n : ℤ) (hn : n ≠ 0) (t : Ix → L) (d₀ : ℕ) (hdpos : 0 < d₀)
    (W₀ : WeierstrassCurve.Affine ℤ) 
    (eW : BernardiRationalPoints W₀ ≃+ Wq.Point),
    let lift := windowBernardiLift Wq eW
    let incl := windowBernardiIncl Wq eW
    ∀ (logUnit : Lˣ →* Multiplicative L)
    (sigma : BernardiRationalPoints W₀ → L)
    (correction : BernardiRationalPoints W₀ → L)
    (normalized : BernardiNormalized
    (bernardiHeight (bernardiUpperLog logUnit) bernardiX (fun x => sigma x * correction x))
    (fun x => T (incl x) (incl x)))
    (disc : AddSubgroup (BernardiRationalPoints W₀))
    (quad : ∀ x y : disc,
    let b := bernardiHeight (bernardiUpperLog logUnit) bernardiX
      (fun z => sigma z * correction z)
    b ↑(x+y) + b ↑(x-y) = 2*b ↑x + 2*b ↑y)
    (small : ∀ i, d₀ • lift i ∈ disc)
    (regular : ∀ x ∈ disc, x ≠ 0 →
    (Nat.sqrt (bernardiX x).den : L) ≠ 0 ∧ sigma x ≠ 0 ∧ correction x ≠ 0 ∧
    bernardiUpperLog logUnit (correction x) = (W₀.b₂ : L) * Q (incl x)^2 / 24)
    {Γpl : Type} (planes : Q484.Spectral.PlanarInput Γpl)
    (e₀ : ℤ) (U Dcr : Matrix (Fin 2) (Fin 2) ℂ)
    (m : MarkIndex Ix (PairIndex Ix) → ℂ) (hu : U.det ≠ 0) (hD : Dcr.det = 1)
    {Base : Type} [Field Base] [NumberField Base]
    (place : Ideal (𝓞 Base)) [place.IsMaximal] [place.LiesOver (Ideal.span {(p : ℤ)})]
    (data : CurvePhysicalInput p place e₀ (scaledMarks (n : L)
      (fun i j => if j = 0 then Q (d₀ • b i) else t i) (fun j : (PairIndex Ix) =>
            let x := d₀ • lift j.val.1
            let y := d₀ • lift j.val.2
            let den := fun z : BernardiRationalPoints W₀ => (Nat.sqrt (bernardiX z).den : L)
            bernardiUpperLog logUnit
              (den (x+y)*sigma x*sigma y/(den x*den y*sigma (x+y))) + t j.val.1 * Q (incl y)))
      (LinearMap.toMatrix s r eCmp.symm.toLinearMap) U Dcr m)
    (d : K)
    {ι : Type 0} (bad : Finset ι) (tamagawa : ι → ℕ) (logarithm : L)
    (hc : ∀ v ∈ bad, 0 < tamagawa v) (hlog : logarithm ≠ 0)
    (hd : d ≠ 0)
    (limit : ∀ k i j, Tendsto (fun n => coeff k (sprungApprox p (aₚ : L) n i j))
      atTop (𝓝 (coeff k (A i j))))
    (low : ∀ k < Fintype.card (Fin (finrank ℚ MW)), signedRowCoeff k V = 0)
    (reg : W),
    let ω := s 0
    let η := s 1
    ∀ (Mf : Matrix (Fin 2) (Fin 2) ℚ_[p])
      (hm : ∀ i j, s.repr (F (s j)) i = ιp (Mf i j))
      (ht : Mf.trace = (aₚ : ℚ_[p]) / p) (hdet : Mf.det = 1 / (p : ℚ_[p])),
    let α := signedAlpha F₀ s F
    let β := signedBeta F₀ s F
    let hli := signed_frobenius_independent p aₚ ha ιp s F Mf hm ht hdet
    let coord := signedCoord s F hli
    ∀ (pair : W →ₗ[L] W →ₗ[L] L)
    (pω : pair ω ω = 0) (pη : pair η η = 0)
    (pωη : pair ω η = algebraMap K L d) (pηω : pair η ω = -algebraMap K L d)
    (hcup : pair (eCmp (r 0)) (eCmp (r 1)) = algebraMap K L d)
    (raw : ∀ c : K, c = 0 ∨ c = 1 → pair reg (η + algebraMap K L c • ω) =
      ((-2 : L) • ((Matrix.of fun i j => H s(i,j)) +
        algebraMap K L c • Matrix.vecMulVec q q)).det /
          (algebraMap K L ((Submodule.span ℤ (Set.range points)).toAddSubgroup.index : K))^2 /
          pair ω (η + algebraMap K L c • ω) ^ (Fintype.card (Fin (finrank ℚ MW)) - 1))
    (ac : Finite Sha → (∃ n : ℕ, ∃ C₀ : Matrix (Fin (finrank ℚ MW)) (Fin n) L,
      Function.Injective C₀.mulVec ∧ (∀ x, q ⬝ᵥ x = 0 ↔ ∃ y, C₀ *ᵥ y = x) ∧
      (Matrix.transpose C₀ * (algebraMap K L (-2/d) • (Matrix.of fun i j => H s(i,j))) * C₀).det ≠ 0) → ∃ u : ℤ_[p]ˣ, signedRowCoeff (Fintype.card (Fin (finrank ℚ MW))) V =
      coord ((φ (u : ℤ_[p]) * bsdScalar Sha (∏ v ∈ bad, tamagawa v) tors logarithm (Fintype.card (Fin (finrank ℚ MW)))) •
        (((1-F)^2 : Module.End L W) reg)))
    (sprung : f 0 ≠ 0 → ∃ (n : ℕ) (g : PowerSeries ℤ_[p]),
      PowerSeries.map φ g = C (φ ((p : ℤ_[p]) ^ n)) * f 0 ∧
      Ideal.span {g} ≤ Ideal.span {ξ 0}),
    (
    (∀ i, (ξ i).order = rkMW ↔ Finite Sha) ∧
    (Finite Sha → ∀ i, (Finite (groupNatural ((σ i).toAddMonoidHom - AddMonoidHom.id (B i))).ker ∧
      Finite ((B i ⧸ ((σ i).toAddMonoidHom - AddMonoidHom.id (B i)).range) ⧸
        (groupNatural ((σ i).toAddMonoidHom - AddMonoidHom.id (B i))).range)) ∧
      ∀ (I : Ideal (PowerSeries ℤ_[p])) [I.IsPrime], I = Ideal.span {PowerSeries.X} →
        Nonempty ((Localization I.primeCompl ⊗[PowerSeries ℤ_[p]] KummerChar (B i))
          ≃ₗ[Localization I.primeCompl] (Fin rkMW → Localization I.primeCompl ⧸
            Ideal.span {algebraMap (PowerSeries ℤ_[p]) (Localization I.primeCompl) PowerSeries.X}))) ∧
    AlgebraicIndependent K (fun j : Bool =>
      if j then signedRegulator q H ((-2/d) ^ Fintype.card (Fin (finrank ℚ MW)) / (tors : K)^2)
        (signedSlope α β (2-(aₚ : K)) ((1-(p : K))/(p : K)))
      else signedRegulator q H ((-2/d) ^ Fintype.card (Fin (finrank ℚ MW)) / (tors : K)^2)
        (signedSlope α β ((p : K) - ((aₚ : K) - 1)^2) (2-(aₚ : K)))) ∧
    (Finite Sha →
    (∀ i, (ξ i).order = Fintype.card (Fin (finrank ℚ MW))) ∧
    (∃ w : ℤ_[p]ˣ, coeff (Fintype.card (Fin (finrank ℚ MW))) (PowerSeries.map φ (ξ 0)) =
      bsdScalar Sha (∏ v ∈ bad, tamagawa v) tors logarithm (Fintype.card (Fin (finrank ℚ MW))) * signedRegulator q H ((-2/d) ^ Fintype.card (Fin (finrank ℚ MW)) / (tors : K)^2)
          (signedSlope α β ((p : K) - ((aₚ : K) - 1)^2) (2-(aₚ : K))) * φ (w : ℤ_[p])) ∧
    (∃ w : ℤ_[p]ˣ, coeff (Fintype.card (Fin (finrank ℚ MW))) (PowerSeries.map φ (ξ 1)) =
      bsdScalar Sha (∏ v ∈ bad, tamagawa v) tors logarithm (Fintype.card (Fin (finrank ℚ MW))) * signedRegulator q H ((-2/d) ^ Fintype.card (Fin (finrank ℚ MW)) / (tors : K)^2)
          (signedSlope α β (2-(aₚ : K)) ((1-(p : K))/(p : K))) * φ (w : ℤ_[p])) ∧
    (∃ n : ℕ, Fintype.card (Fin (finrank ℚ MW)) ≤ n ∧ (∀ i, (f i).order = n) ∧
      coeff n (f 0) / coeff n (f 1) =
        algebraMap K L ((p : K) - ((aₚ : K) - 1)^2) * signedRegulator q H ((-2/d) ^ Fintype.card (Fin (finrank ℚ MW)) / (tors : K)^2)
          (signedSlope α β ((p : K) - ((aₚ : K) - 1)^2) (2-(aₚ : K))) /
        (algebraMap K L (2-(aₚ : K)) * signedRegulator q H ((-2/d) ^ Fintype.card (Fin (finrank ℚ MW)) / (tors : K)^2)
          (signedSlope α β (2-(aₚ : K)) ((1-(p : K))/(p : K)))) ∧
      Transcendental K (coeff n (f 0) / coeff n (f 1))) ∧
    signedSeriesIndependent K L f))

set_option backward.isDefEq.respectTransparency false in
theorem signedOrdersFrob.station (p : ℕ) [Fact p.Prime] (aₚ : ℤ)
    (D : Type uD) [AddCommGroup D] [Module (PowerSeries ℤ_[p]) D]
    (col : Fin 2 → D →ₗ[PowerSeries ℤ_[p]] PowerSeries ℤ_[p])
    {Γ : Type uΓ} {R : Type uR} {P : Type*} [Group Γ] [TopologicalSpace Γ] [AddCommGroup R]
    [DistribMulAction Γ R] [TopologicalSpace R] [IsTopologicalAddGroup R]
    [AddCommGroup P] (away : AddSubgroup (Γ → R)) (locInf : (Γ → R) → P)
    (hloc : ∀ a b, a ∈ signedCocycles Γ R → b ∈ signedCocycles Γ R →
      locInf (a + b) = locInf a + locInf b)
    (tate : D →+ P →+ AddCircle (1 : ℚ))
    (hz : ∀ m, locInf (signedCoboundary Γ R m) = 0)
    (σ : ∀ i, ↥(selmerSignedGroup away locInf tate (col i) hloc) ≃+
      ↥(selmerSignedGroup away locInf tate (col i) hloc))
    [∀ i, Module (PowerSeries ℤ_[p]) (KummerChar (selmerSignedGroup away locInf tate (col i) hloc))]
    (ξ : Fin 2 → PowerSeries ℤ_[p]) (Sha : Type uSha) [Nonempty Sha]
    (hp : 2 < p) (ha : (p : ℤ) ∣ aₚ)
    [Module (PowerSeries ℤ_[p]) (KummerChar (selmerStrictGroup away locInf hloc))]
    (perfect : Function.Surjective tate) (hr : 0 < rkMW)
    (run : signedOrdersFrob Wq p aₚ D col away locInf hloc tate hz σ ξ Sha hp ha perfect hr) :
    signedStationOrders Wq p aₚ D col away locInf hloc tate hz σ ξ Sha hp ha perfect hr := by
  unfold signedStationOrders
  intro S B N inc loc L F₀ W _ _ _ _ _ _ _ _ _ _ _ _ s v ιp φ F K roots
  intro V Z f A h g e decomp M _ _ _ rank κ restriction surj pt _ reverseTate continuousCol htor lenH lenG
  intro coleman fraction Q T hs base points lifted b q H

  intro Mcr _ _ r eCmp fcr comm cyclic n hn t d₀ hdpos W₀
  intro eW lift incl logUnit sigma correction normalized disc quad small regular Γpl planes e₀ U Dcr m hu hD Base _ _ place _ _ data
  intro d ι bad tamagawa logarithm hc hlog hd limit low reg ω η Mf hm ht hdet
  obtain ⟨htrace,hdetcr₀⟩ := stationTraceDet p aₚ ιp s v r eCmp fcr comm Mf hm ht hdet
  intro α β hli coord pair pω pη pωη pηω hcup
  obtain ⟨cup,alt,hs₀,hcup'⟩ := stationPair s r eCmp d hd pair pω pη pωη pηω hcup
  have mark : SignedMarking F₀ s v Q T b :=
    Q484.JointCrystal.SignedMarking.of_station_cyclic r eCmp fcr aₚ p (Fact.out : p.Prime)
      comm cyclic htrace hdetcr₀ cup alt hs₀ hcup' n hn t d₀ hdpos W₀ hs lift incl (windowBernardiRep Wq eW) logUnit
      sigma correction normalized disc quad small regular planes e₀ U Dcr m hu hD (data.chosen p place hu (by rw [hD]; exact one_ne_zero)).window.station
  unfold signedOrdersFrob at run
  exact run (L:=L) (W:=W) (F₀:=F₀) s v ιp V Z f A e decomp rank κ restriction surj pt reverseTate continuousCol
    htor lenH lenG coleman fraction Q T hs mark d bad tamagawa logarithm hc hlog hd limit low reg Mf hm ht hdet
    pair pω pη pωη pηω

#print axioms signedOrdersFrob.station
end Q484.Signed
