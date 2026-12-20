import Q484.SingleCrystal.ChainShiftHeight
import Q484.SingleCrystal.ChainWords
import Q484.SingleCrystal.ChainLocal
import Q484.MovingCompare.OrbitRegisterWindow
import Q484.MovingCompare.OrbitRegisterBasis
import Q484.Upper.RegisterWidth
import Q484.JointCrystal.CurveBoxProduct
import Q484.JointCrystal.CurveBoxEvent
import Q484.Upper.BoxResolvedLocal
import Q484.Upper.OrbitInstance
namespace Q484.JointCrystal
open Q484.PositiveSection
open Q484.Quant Q484.Spectral Q484.MovingCompare Q484.Corners
open Q484.Upper Q484.Height Q484.Crystal Q484.General
open Q484.Main (sampledIndex integralSolutions)
open Q484.Readout Q484.Smooth Q484.Scales Q484.Compression Q484.Stopping Q484.Tensor Filter
open scoped Classical
set_option maxHeartbeats 22000000
set_option synthInstance.maxHeartbeats 400000
set_option Elab.async false
set_option maxRecDepth 8192
set_option synthInstance.maxSize 8192
set_option backward.isDefEq.respectTransparency false

theorem curveBoxWideInstalled {I : Type} [LinearOrder I] [Fintype (Col I (PairIndex I))]
    [DecidableEq (Col I (PairIndex I))] {d k : ℕ}
    (h : Fin d ≃ Col I (PairIndex I))
    (u v₀ : Matrix (Fin 2) (Fin 2) ℂ) (hu : u.det ≠ 0) (hv : v₀.det ≠ 0)
    (mark : MarkIndex I (PairIndex I) → ℂ) (cross : Cross I (PairIndex I) ℂ)
    {e : Fin k → Col I (PairIndex I)}
    {initial : Set ((Fin k → Col I (PairIndex I)) → ℤ)}
    {p b : ℕ} {j q : ℕ → ℕ} {pool : ℕ → Finset ℕ} (hb : 0 < b)
    (hs : ∀ᶠ r in atTop, DenseSelectedAt e (tensorPower k (rawFrame u v₀ mark))
      initial k p b (d^k) r (j r) (q r) (pool r))
    (hk : 2 ≤ k) {a : ℝ} (ha : 0 < a) (hchoose : b = 100*(d^k)*k) (ha'₀ : a = 1/(b:ℝ)) (C z : ℝ) (d₀ dBox exponent cc : ℕ)
    (hd₀ : 2 ≤ d₀) (hde : d₀ ≤ exponent+135) (he : 3*(10*z)+4 ≤ ((exponent+135:ℕ):ℝ)) (hz : 2*((k:ℝ)+65) ≤ z) (hz' : ((dBox+10:ℕ):ℝ) ≤ 10*z) :
    ∀ᶠ r in atTop,
      let F := stageSystem (tensorPower k (rawFrame u v₀ mark)) initial (d^k) (level b (d^k)) (cutoff b) r (j r)
      let P := pool r
      let m := sampledIndex F P (q r)
      let D := degree b r (j r)
      let N := m^k
      let R := smoothR m
      let β := Fin ⌈X m^3⌉₊
      let J := jetOrder m
      let J₀ := m*⌈R⌉₊^(k+65)
      let side := ⌊(m:ℝ)*(D:ℝ)^(2*a)*R^C⌋₊
      let Wmax := (2:ℝ)^((m:ℝ)*R^((dBox+10:ℕ):ℝ))
      let tol := (2:ℝ)^(-3*precision a m D)
      let M := fun _ : Fin k => curveBoxBasis h u v₀ mark cross
      let direction := pureCoordinates k (jetDirection I (PairIndex I) ℂ ∘ h)
      let k₃ := k*(⌈X m^3⌉₊*d)
      let m₁ := d^k*⌈X m^3⌉₊^k
      let s := gridS k m
      ∀ [NeZero N] [Nonempty β] {K K₀ : Type} [Field K₀] [NumberField K₀]
        [Field K] [NumberField K] [Algebra K₀ K] [IsScalarTower ℚ K₀ K]
        [FiniteDimensional K₀ K] [IsGalois K₀ K] [Fintype (K ≃ₐ[K₀] K)]
        (P₀ : (↥(allSelections (Fin k) (β × Fin d)) → ZMod N) → Prop)
        [Fintype (Subtype P₀)] [DecidableEq (Subtype P₀)],
      let G := Multiplicative (Fin d → ZMod N)
      let full := collapsedFull (↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)) (Fin k → β)
      let X₀ := Subtype P₀ × ((RetainedBox full m J × (Fin k × β → G)) × (Fin k × β → JetIndex d J₀))
      let Ξ := (Fin (m₁*s) × Bool) × ((Fin k → ℤ) ⊕ Finset (Fin k))
      ∀ [∀ l : ↥P, Fact l.val.Prime] (haux : q r ∣ N) (hd : ∀ l : ↥P, l.val ∣ N)
        (W : ∀ l : ↥P, Submodule (ZMod l.val) ((Fin k → Col I (PairIndex I)) → ZMod l.val))
        (hc : ∀ l : ↥P, IsCompl (reducedEquationLattice l.val F) (W l))
        (f : ∀ l : ↥P, W l →ₗ[ZMod l.val] reducedEquationLattice l.val F),
      let S₀ := samplingSubgroup e P haux hd (fun l => pulledGraph (hc l) (f l))

      ∀ (σ : (K ≃ₐ[K₀] K) →* CoordinateAut (Fin k → Col I (PairIndex I)) N)
        (e₀ : ℤ), Nonempty (ActualColumnImage I k e₀ P hd σ) →
      let t := Scales.count b r (j r)
      let y := window b r (j r)
      let event := fun g => complementEvent (fun l : ↥P => reducedEquationLattice l.val F) W hc
        (fun l => reduceRepresentation (hd l) σ) t g f
      0 < t → 0 < y → (∀ l ∈ P, y ≤ l) →
      let P₁ := ↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)
      let W₀ := (P₁ → ZMod N) × (Fin k × β → JetIndex d J₀)
      let T := Fin (m₁*s) × Bool
      let budget := (m:ℝ)*R^((exponent+135:ℕ):ℝ)
      let δ := (1/2:ℝ)^(⌈precision 0 m D * R ^ ((d₀+1:ℕ):ℝ)⌉₊/8)
      ∀ [Fintype S₀] (τ : K →ₐ[ℚ] ℂ) (ii : K₀) (deg : ℕ)
        (hii : τ (algebraMap K₀ K ii) = Complex.I)
        (hK : Module.finrank ℚ K ≤ m^deg)
        (hdisc : |(NumberField.discr K : ℝ)| ≤ ((m : ℝ)^deg)^(Module.finrank ℚ K))
        {H : ℕ} (idx : ((Fin k₃ → Fin N) × (W₀ × JetIndex (fullᶜ).card J)) ≃ Fin H)
        {W₂ κ : Type} [Fintype W₂] [DecidableEq W₂] [Fintype κ] [DecidableEq κ]
        (col : ((Fin k → Fin N) × (W₂ × JetIndex (fullᶜ).card J)) ≃ Fin H)
        (hH : 0 < H) (hsize : H*N^m₁ ≤ 2^(auxU k m/2)) (hX : Fintype.card X₀ = H*N^m₁)
        (hs₀ : 0 < m₁*s)
        {b₀ : ℕ} [Nonempty (sliceData H m₁ N s)] (hb₀ : 0 < b₀) (data : Fin b₀ ≃ sliceData H m₁ N s)
        (row : X₀ ≃ Fin H × (↥full → Fin m × Multiplicative S₀))
        (key : Fin m₁ ↪ (Fin k → κ))
        (coord : Fin m₁ ≃ ↥full × (Fin k → Col I (PairIndex I)))
        (rest : T → W₂ → (Fin k → κ) → (↥full → Multiplicative S₀) → ℂ × ((P₁ ⊕ (Fin k → β)) → ℂ))
        (b' : T → W₂ → Fin k → κ → ℂ)
        (U V : T → Matrix (Fin H) (Fin H) ℂ) (huv : ∀ t, U t * V t = 1) (hvu : ∀ t, V t * U t = 1)
        {S : Type} {k₂ : ℕ}
        (letter : Ξ → (Fin k₂ → ℤ) ⊕ Finset (Fin k₂)) (sign : Ξ → ℤ)
        (raw : S → Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) K)
        (shift : Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) K)
        (pick : Ξ × (Fin k × β) → S)
        (coef : ↥(allSelections (Fin k) (β × Fin d)) → P₁ ⊕ (Fin k → β) → K)
        (χ : Fin k × β → G → G →* Kˣ) (ζ : K) (Q : Fin k × β → G → Fin d → ZMod N),
      let Z := letterBlocks (G := G) P₀ full m J J₀ letter sign (fun p => raw (pick p)) coef χ ζ Q
      let v := fun (r : ↥full) (g : Multiplicative S₀) (p : Fin m₁) =>
        if (coord p).1 = r then g.toAdd.val (coord p).2 else 0
      let H₀ := fun (r : ↥full) (p : Fin m₁) =>
        if (coord p).1 = r then tensorPower k (rawFrame u v₀ mark) (coord p).2 else 0
      let e₁ := passiveEquiv (spectatorEquiv (orbitEquiv full m J (Multiplicative S₀)) W₂) col
      let lhs := fun t => passiveTransport row e₁ (U t)
      let rhs := fun t => passiveTransport e₁ row (V t)
      let phase := fun t : T => coordinatePhase (gridCoefficient full key v H₀ (rest t)) (b' t) (key (gridActive t))
      let principal := fun t l => lhs t * selectionAlphabet N Finset.univ (phase t)
        (spectatorAction W₂ (labelAction full m J)) l * rhs t
      (∀ l mask, letter l = Sum.inr mask → sign l = 1 ∨ sign l = -1) →
      (∀ i j, ((1 : ℕ) : K) * coef i j ∈ (integralClosure ℤ K).toSubring) →
      (∀ ψ : K →+* ℂ, ∀ i j, ‖ψ (coef i j)‖ ≤ 1) →
      (∀ p, Function.Injective (χ p)) → ζ ^ N = 1 →
      ((1-shift).rank:ℝ)*R^31 ≤ Fintype.card (JetIndex d J₀ × G) * (2*(cc:ℝ)) →
      let shifted := fun t : Option S => Option.elim t 1 raw * shift
      Q484.Local.jointEnvelope (fun z => ∃ t i j, shifted t i j = z)
        ((m:ℝ)*R^(exponent+101)*Real.log 2) →
      (∀ (ψ : K →+* ℂ) t i j, ‖ψ (shifted t i j)‖ ≤ (2:ℝ)^((m:ℝ)*R^(exponent+101))) →
      Q484.PositiveSection.physicalOutput X₀ T k K m d₀ R δ τ.toRingHom (fun t l => Z (t,l)) principal →
      (∀ g, event g →
        let Sg := S₀.map (σ g).toAddEquiv.toAddMonoidHom
        BoxStageInput (k := k₃) (m := m) (J := J) (J₀ := J₀) (G := G)
          (Equiv.arrowCongr (Equiv.refl (Fin k)) h) Sg P₀ (orbitEmbedding τ g).toRingHom
          M direction side ⌈R⌉₊ tol Z Wmax) →
      Nonempty (OrbitStream event (auxU k m) m deg budget R (precision a m D)) := by
  have scale := curveBoxScales hb hs
  have ha₁ : k+180 ≤ exponent+130 := by
    push_cast at he
    exact_mod_cast (show (k:ℝ)+180 ≤ (exponent:ℝ)+130 by linarith)
  filter_upwards [curveLetterMix scale (by omega : 0 < k) (exponent+130) cc d ha₁, curveBoxLocal h u v₀ hu hv mark cross hb hs hk ha hchoose ha'₀ C z
      ((exponent+135:ℕ):ℝ) (8*(cc:ℝ)) dBox (by positivity) he hz hz',
    eventual_orbit_register_window scale hk d cc exponent hd₀ hde ha,
    node_matrix scale (by omega : 0 < k), full_scale scale k,
    (smooth_top.comp scale.m_top).eventually (eventually_ge_atTop 1),
    (smooth_top.comp scale.m_top).eventually (eventually_ge_atTop 4),
    (smooth_top.comp scale.m_top).eventually (eventually_ge_atTop ((k * (3 * 2^k) : ℕ):ℝ)),
    scale.m_top.eventually (eventually_ge_atTop 1),
    (scale.U_R k 1 (show (0:ℝ) < 1 by norm_num)).def zero_lt_one] with r mix loc win hm hf hr hr₄ hlen₀ hm₀ hu₀
  intro F P m D N R β J J₀ side Wmax tol M direction k₃ m₁ s nz ne K K₀ _ _ _ _ _ _ _ _ _ P₀ _ _
  intro G full X₀ Ξ primes haux hd W hc f S₀ σ e₀ hσ t y event ht hy hl
  intro P₁ W₀ T budget δ fs τ ii deg hii hK hdisc H idx W₂ κ _ _ _ _ col hH hsize hX hs₀ b₀ _ hb₀ data
  intro row key coord rest b' U V huv hvu S k₂ letter sign raw shift pick coef χ ζ Q Z
  intro v H₀ e₁ lhs rhs phase principal hsign hcoef harch hχ hζ hshift shifted henv hinf phys models
  have hu₁ : (auxU k m:ℝ) ≤ R := by
    have hauxU : (auxU k m:ℝ) ≤ |R| := by
      simpa only [Real.rpow_one, Real.norm_eq_abs, Nat.abs_cast, one_mul] using hu₀
    rwa [abs_of_nonneg (show 0 ≤ R from zero_le_one.trans hr)] at hauxU
  have hx₁ : 0 < Fintype.card X₀ := by rw [hX]; exact Nat.mul_pos hH (pow_pos (NeZero.pos N) _)
  letI : NeZero k := ⟨by omega⟩
  have hdim₁ : Fintype.card (JetIndex d J₀ × G) ≤ 2^(auxU k m/2) :=
    (curveShiftDimension (T := Fin k × β) (G := G) (J := JetIndex d J₀)
      (A := Subtype P₀) (B := RetainedBox full m J) hx₁).trans (hX.trans_le hsize)
  have hraw := @curveShiftHeight K _ _ _ _ _ _ m (auxU k m/2) exponent (k*(3*2^k)) R
    hm₀ hr₄ ((Nat.cast_le.mpr (Nat.div_le_self _ 2)).trans hu₁) hlen₀ hdim₁ shifted henv hinf
  have hg : Fintype.card G ≤ m^(k*d) := by
    rw [Fintype.card_congr (Multiplicative.toAdd : G ≃ (Fin d → ZMod N)),
      Fintype.card_fun, Fintype.card_fin, ZMod.card, pow_mul]
  have mixed := mix (G := G) hg (K := K) (Ξ := Ξ) (S := S) (k₂ := k₂)
    P₀ full letter sign raw shift pick coef χ ζ Q hsign hcoef harch hχ hζ
    (hX.trans_le hsize) hshift @hraw
  have words : ∃ corr : Matrix X₀ X₀ K,
        ((1-corr).rank:ℝ) * R^29 ≤ Fintype.card X₀ * (8 * (cc:ℝ)) ∧
        ∀ {n' l' : ℕ} (x' : ℝ) (digits : Fin (n'*l') × Bool → ℤ → List Ξ),
          (∀ t z, (digits t z).length ≤ k * (3 * 2^k)) →
          Nonempty (WordSize (n := n') (l := l') x' (fun a => Z a * corr) digits budget ((2:ℝ)^budget)) :=
    ⟨_,mixed.1,mixed.2⟩
  obtain ⟨w,A,B,hw,hw',hBA,hA,hQ,hmod,res⟩ := loc
  let enum : Fin (d^k) ≃ (Fin k → Col I (PairIndex I)) := (Fintype.equivFinOfCardEq (by
    rw [Fintype.card_fun, ← Fintype.card_congr h, Fintype.card_fin, Fintype.card_fin])).symm
  obtain ⟨hi,hnp,hbnd,run⟩ := res enum (K := K) (K₀ := K₀) P₀ haux hd W hc f
  have hcard : Fintype.card ↥full ≤ auxU k m := by
    simpa only [full, collapsedFull, Fintype.card_coe, Finset.card_map, Finset.card_univ,
      Fintype.card_fun, Fintype.card_fin, β] using hf.2.1
  change 1 ≤ R at hr
  have hbnd' : Real.exp (((k:ℝ)+6)*m*Real.log m) ^ Fintype.card ↥full ≤ (2:ℝ)^((m:ℝ)*R^(d₀-1)) :=
    (hm _ hcard).trans (Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hr (by omega : 1 ≤ d₀-1)) (Nat.cast_nonneg m)))
  obtain ⟨inv,hda,_,ha₀,hd₁,hforward⟩ := joint_grid_input S₀ (tensorPower k (rawFrame u v₀ mark)) hbnd coord.toEmbedding
  have hdim : m₁ = d^k*full.card := by
    simp only [m₁,full,collapsedFull,Finset.card_map,Finset.card_univ,Fintype.card_fun,Fintype.card_fin,β]
  have hlabel := index_card_multiplicative S₀ m hi
  rw [Fintype.card_congr (Multiplicative.toAdd :
    Multiplicative ((Fin k → Col I (PairIndex I)) → ZMod N) ≃ ((Fin k → Col I (PairIndex I)) → ZMod N)),
    Fintype.card_fun,ZMod.card, ← Fintype.card_congr enum,Fintype.card_fin] at hlabel
  have hx := hx₁
  refine win (n := m₁) (J := J) (H := H) (I := X₀) (κ := κ) (Λ := Multiplicative S₀)
    (F := ↥full → Multiplicative ((Fin k → Col I (PairIndex I)) → ZMod N)) (K := K)
    W₂ full col row key v H₀ rest b' (jointFrequency coord.toEmbedding) _ inv hda hforward U V huv hvu
    τ Z (fun t l => (t,l)) (hX.trans_le hsize) hdim hlabel.symm hx words phys event ii _ deg b₀
    data hii ha₀ hd₁ hbnd' hs₀ hK hdisc ?_
  intro corr hcorr digits hlen hm' j₁
  have hev := (Finset.mem_filter.mp j₁.property).2.2
  have local₀ := (run σ e₀ hσ j₁.val ht hy hl hev).2.2.2
  exact local₀ (⟨0,hs₀⟩,false) τ Z (models j₁.val hev) corr hcorr idx col
    (registerWidth idx col hH) hH hsize hX hb₀ data digits hlen hm'
end Q484.JointCrystal
