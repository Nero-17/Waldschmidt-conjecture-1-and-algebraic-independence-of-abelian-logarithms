import Q484.SingleCrystal.WindowLetters
import Q484.SingleCrystal.ChainWindowInstalled
import Q484.SingleCrystal.ChainShiftInput
import Q484.JointCrystal.ManyNodeWindowDirection
import Q484.CompareFull.PrincipalInverse
import Q484.MixedFull.CharacterFrequency
namespace Q484.JointCrystal
open Q484.PositiveSection
open Q484.Quant Q484.Spectral Q484.MovingCompare Q484.Corners
open Q484.Upper Q484.Height Q484.Crystal Q484.General
open Q484.Main (sampledIndex integralSolutions)
open Q484.Readout Q484.Smooth Q484.Scales Q484.Compression Q484.Stopping Q484.Tensor Filter
open scoped Classical
set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 400000
set_option Elab.async false
set_option maxRecDepth 8192
set_option synthInstance.maxSize 8192
set_option backward.isDefEq.respectTransparency false



open Q484.CompareFull Q484.Mixed
theorem chainWindowLetters {I : Type} [LinearOrder I] [Fintype (Col I (PairIndex I))]
    [DecidableEq (Col I (PairIndex I))] {d k : ℕ}
    (h : Fin d ≃ Col I (PairIndex I))
    (u v₀ : Matrix (Fin 2) (Fin 2) ℂ)
    (mark : MarkIndex I (PairIndex I) → ℂ) (cross : Cross I (PairIndex I) ℂ)
    {K K₀ : Type} [Field K₀] [NumberField K₀] [Field K] [NumberField K] [Algebra K₀ K]
    [IsScalarTower ℚ K₀ K] [FiniteDimensional K₀ K] [IsGalois K₀ K] [Fintype (K ≃ₐ[K₀] K)]
    (a C : ℝ) (d₀ exponent cc m D : ℕ) [NeZero (m^k)] [Nonempty (Fin ⌈X m^3⌉₊)]
    (S₀ : AddSubgroup ((Fin k → Col I (PairIndex I)) → ZMod (m^k)))
    (σ : (K ≃ₐ[K₀] K) →* CoordinateAut (Fin k → Col I (PairIndex I)) (m^k))
    (event : (K ≃ₐ[K₀] K) → Prop) :

      let N := m^k
      let R := smoothR m
      let β := Fin ⌈X m^3⌉₊
      let J := jetOrder m
      let J₀ := m*⌈R⌉₊^(k+65)
      let side := ⌊(m:ℝ)*(D:ℝ)^(2*a)*R^C⌋₊
      let Wmax := (2:ℝ)^((m:ℝ)*R^((d₀+10:ℕ):ℝ))
      let tol := (2:ℝ)^(-3*precision a m D)
      let M := fun _ : Fin k => curveBoxBasis h u v₀ mark cross
      let direction := pureCoordinates k (jetDirection I (PairIndex I) ℂ ∘ h)
      let k₃ := k*(⌈X m^3⌉₊*d)
      let m₁ := d^k*⌈X m^3⌉₊^k
      let s := gridS k m
      let e := Equiv.arrowCongr (Equiv.refl (Fin k)) h
      let P₀ := allowedLabels β (S₀.map (targetEquiv N e).toAddMonoidHom : Set _)
      let G := Multiplicative (Fin d → ZMod N)
      let full := collapsedFull (↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)) (Fin k → β)
      let X₀ := Subtype P₀ × ((RetainedBox full m J × (Fin k × β → G)) × (Fin k × β → JetIndex d J₀))
      let Ξ := (Fin (m₁*s) × Bool) × ((Fin k → ℤ) ⊕ Finset (Fin k))
      let P₁ := ↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)
      let W₀ := (P₁ → ZMod N) × (Fin k × β → JetIndex d J₀)
      let T := Fin (m₁*s) × Bool

      let W₂ := (P₁ → ZMod N) × ((Fin k × β → JetIndex d J₀) × (Fin (k₃-k) → Fin N))
      let cutoff := ⌈precision 0 m D * R ^ ((windowPhysicalDegree d₀+1:ℕ):ℝ)⌉₊
      let ε := (1/2:ℝ)^(cutoff/4)
      ∀ [Fintype S₀] (τ : K →ₐ[ℚ] ℂ) (ii : K₀)
        (hii : τ (algebraMap K₀ K ii) = Complex.I)
        {H : ℕ} (idx : ((Fin k₃ → Fin N) × (W₀ × JetIndex (fullᶜ).card J)) ≃ Fin H)
        (row : (((P₁ → ZMod N) × (Fin k × β → JetIndex d J₀ × G)) × JetIndex (fullᶜ).card J) ≃ Fin H)
        (col : ((Fin k → Fin N) × (W₂ × JetIndex (fullᶜ).card J)) ≃ Fin H)
        (hH : 0 < H) (hsize : H*N^m₁ ≤ 2^(auxU k m/2)) (hX : Fintype.card X₀ = H*N^m₁)
        (hs₀ : 0 < m₁*s)
        {b₀ : ℕ} [Nonempty (sliceData H m₁ N s)] (hb₀ : 0 < b₀) (data : Fin b₀ ≃ sliceData H m₁ N s)
        (coord : Fin m₁ ≃ ↥full × (Fin k → Col I (PairIndex I)))
        (order : Fin k₃ ≃ Fin k × β × Fin d) (slot : T → Fin k ↪ Fin k₃)
        (B : ℝ) (run : physicalInput k d (windowPhysicalDegree d₀) m D B)
        (A : Fin k → Matrix (Fin d) (Fin d) ℂ) (hAM : ∀ a, A a * M a = 1)
        (hM : ∀ a i j, ‖M a i j‖ ≤ B) (hA : ∀ a i j, ‖A a i j‖ ≤ B)
        (hJ : 0 < J₀) (hm : 1 ≤ m) (he : 29 ≤ exponent) (hr : 4 ≤ R) (hc : (cc:ℝ) ≤ R)
        (base : (Fin k × β) × BoundedFrequency d m → Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) K)
        (input : CurveShiftInput m exponent cc R base)
        (bad : ℕ) (B₀ : ℝ) (hb : bad * ⌊R⌋₊^40 ≤ 2 * Fintype.card G)
        (hB₀ : 1 ≤ B₀) (hbound : B₀+1 ≤ (2:ℝ)^((m:ℝ)*R^(windowPhysicalDegree d₀-4)))
        (ζ : K) (hz : ζ ^ N = 1) (hζ : τ ζ = ZMod.stdAddChar (1 : ZMod N)),
      let pick := fun l : Ξ × (Fin k × β) =>
        (l.2, activeFrequency (m := m) order (targetGridKey e coord (gridActive l.1.1))
          (Sum.elim id (fun _ => 0) l.1.2) l.2)
      ∀ (χ₀ : G → G →* Kˣ) (hi : Function.Injective χ₀)
        (hmul : ∀ a b, χ₀ (a*b) = χ₀ a * χ₀ b)
        (w : ↥(allSelections (Fin k) (β × Fin d)) → P₁ ⊕ (Fin k → β) → K)
        (hw : ∀ i j, τ (w i j) = expandMatrix (fullSelectionIndices (Fin k) (β × Fin d))
          (fullDirectionMatrix β direction) i j)
        (hint : ∀ i j, ((1:ℕ):K) * w i j ∈ (integralClosure ℤ K).toSubring)
        (hall : ∀ ψ : K →+* ℂ, ∀ i j, ‖ψ (w i j)‖ ≤ 1),
      let χ := fun _ : Fin k × β => χ₀
      let Z := letterBlocks (G := G) P₀ full m J J₀ (towerLetter slot) towerSign (fun p => base (pick p)) w χ ζ divisionQ
      (∀ (p : Fin k → β × Fin d) (z : Fin k → ℤ), (∀ a, (z a).natAbs ≤ m) →
        let Z₀ := globalShiftIdeal τ.toRingHom J₀ χ divisionQ divisionQ_bijective (fun a => M a.1) order
          (activeShift (activeEmbedding order p) z)
        (∀ a i j, ‖Z₀ a i j‖ ≤ B₀) ∧
        ∀ a, ∃ L E' : Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) ℂ,
          (base (a,activeFrequency order p z a)).map τ.toRingHom = Z₀ a + L + E' ∧ L.rank ≤ bad * (jetIndices d J₀).card ∧
            ∀ i j, ‖E' i j‖ ≤ ε) →
      (∀ g, event g →
        let Sg := S₀.map (σ g).toAddEquiv.toAddMonoidHom
        BoxStageInput (k := k₃) (m := m) (J := J) (J₀ := J₀) (G := G)
          (Equiv.arrowCongr (Equiv.refl (Fin k)) h) Sg P₀ (orbitEmbedding τ g).toRingHom
          M direction side ⌈R⌉₊ tol Z Wmax) →
      WindowLetters h u v₀ mark cross a C d₀ exponent cc m D S₀ σ event := by
  run_tac do dbg_trace "LP_TACTIC 106"
  intro N R β J J₀ side Wmax tol M direction k₃ m₁ s e P₀ G full X₀ Ξ P₁ W₀ T W₂ cutoff ε
  run_tac do dbg_trace "LP_TACTIC 107"
  intro fs τ ii hii H idx row col hH hsize hX hs₀ b₀ sl hb₀ data coord order slot B run A hAM hM hA
  run_tac do dbg_trace "LP_TACTIC 108"
  intro hJ hm he hr hc base input bad B₀ hb hB₀ hbound ζ hz hζ pick χ₀ hi hmul w hw hint hall χ Z hs box
  run_tac do dbg_trace "LP_TACTIC 109"
  obtain ⟨shift,rank,env,arch⟩ := input.install hm he hr hc
  run_tac do dbg_trace "LP_TACTIC 110"
  have hm₁ : 0 < m₁ := Nat.pos_of_mul_pos_right hs₀
  run_tac do dbg_trace "LP_TACTIC 111"
  have hx : 0 < Fintype.card X₀ := by rw [hX]; exact Nat.mul_pos hH (pow_pos (NeZero.pos N) _)
  run_tac do dbg_trace "LP_TACTIC 112"
  have hiw : ∀ i j, w i j ∈ (integralClosure ℤ K).toSubring := by simpa using hint
  let orb := orbitEquiv full m J (Multiplicative S₀)
  let fr := fun t : T => globalRegister divisionQ (divisionQ_bijective (N:=N)) order
    (uniformPick (activeEmbedding order (targetGridKey e coord (gridActive t)))) J₀
  run_tac do dbg_trace "LP_TACTIC 116"
  have inv := principalInverse τ.toRingHom J₀ χ (fun _ => hi) M A divisionQ hAM fr row col
  run_tac do dbg_trace "LP_TACTIC 117"
  have phys := chainWindowInstalled k d (windowPhysicalDegree d₀) m D B run
    (G:=G) (K:=K) (P₁:=JetIndex (fullᶜ).card J) (Y₁:=↥full → Fin m × Multiplicative S₀) (H₁:=H) (m:=m₁) (r:=k₃) (I:=T) M direction e S₀ coord order τ.toRingHom
    w hw ζ hζ divisionQ divisionQ_bijective χ (fun _ => hi) A hAM hM hA hJ orb row col hiw hall
    hz hm₁ hb hB₀ hbound divisionQ_mul (fun _ => hmul) gridActive (hX.trans_le hsize) hx slot base hs
  run_tac do dbg_trace "LP_TACTIC 121"
  have hdir : globalDirectionValue M direction e coord = _ := curveNodeWindowDirection h u v₀ mark cross coord
  dsimp only at phys
  run_tac do dbg_trace "LP_TACTIC 123"
  rw [hdir] at phys
  unfold WindowLetters
  run_tac do dbg_trace "LP_TACTIC 125"
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ Result accept
  let UU := jointMatrix (fun a => simplexSampleU τ.toRingHom (χ a) J₀ (M a.1) (divisionQ (N:=N) (d:=d) a))
  let VV := jointMatrix (fun a => simplexSampleD τ.toRingHom (χ a) J₀ (A a.1) (divisionQ (N:=N) (d:=d) a))
  run_tac do dbg_trace "LP_TACTIC 128"
  have ac₁ := accept (κ:=Option (β × Fin d)) (W₂:=W₂)
    (H:=H) (b₀:=b₀) P₀ τ ii hii idx col hH hsize hX hs₀ hb₀ data
  run_tac do dbg_trace "LP_TACTIC 130"
  have ac₂ := ac₁ (k₂:=k₃) (S:=(Fin k × β) × BoundedFrequency d m)
    (((Equiv.refl (Subtype P₀)).prodCongr (multiJointRows (RetainedBox full m J) (Fin k × β) G d J₀)).trans
      (globalPassiveRow (targetGridLabels e S₀ β) orb row))
    (targetGridEmbedding e coord) coord (fun _ => globalBothRest M direction S₀)
    (fun t => uniformGridOffset e coord order (gridActive t) J₀)
    (fun t => globalPassiveCore (fr t) row col UU)
    (fun t => (globalPassiveCore (fr t) row col VV.transpose).transpose) inv.1 inv.2
  run_tac do dbg_trace "LP_TACTIC 137"
  have ac₃ := ac₂ (towerLetter slot) towerSign base shift pick w χ ζ divisionQ
  run_tac do dbg_trace "LP_TACTIC 138"
  have ac₄ := ac₃ (fun l _ _ => towerSign_eq l) hint hall (fun _ => hi) hz rank env arch
  run_tac do dbg_trace "LP_TACTIC 139"
  have ac₅ := ac₄ phys
  run_tac do dbg_trace "LP_TACTIC 140"
  exact ac₅ box
#print axioms chainWindowLetters
end Q484.JointCrystal
