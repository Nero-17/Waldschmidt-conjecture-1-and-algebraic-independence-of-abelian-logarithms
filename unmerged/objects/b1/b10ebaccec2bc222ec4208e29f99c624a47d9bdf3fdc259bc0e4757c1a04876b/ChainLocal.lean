import Q484.JointCrystal.CurveBoxProduct
import Q484.JointCrystal.CurveBoxEvent
import Q484.Upper.BoxResolvedLocal
import Q484.Upper.OrbitInstance
namespace Q484.JointCrystal
open Q484.Quant Q484.Spectral Q484.MovingCompare Q484.Corners
open Q484.Upper Q484.Height Q484.Crystal Q484.General
open Q484.Main (sampledIndex integralSolutions)
open Q484.Readout Q484.Smooth Q484.Scales Q484.Compression Q484.Stopping Q484.Tensor Filter
open scoped Classical
set_option maxHeartbeats 13000000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 8192
set_option backward.isDefEq.respectTransparency false

theorem curveBoxLocal {I : Type} [LinearOrder I] [Fintype (Col I (PairIndex I))]
    [DecidableEq (Col I (PairIndex I))] {d k : ℕ}
    (h : Fin d ≃ Col I (PairIndex I))
    (u v₀ : Matrix (Fin 2) (Fin 2) ℂ) (hu : u.det ≠ 0) (hv : v₀.det ≠ 0)
    (mark : MarkIndex I (PairIndex I) → ℂ) (cross : Cross I (PairIndex I) ℂ)
    {e : Fin k → Col I (PairIndex I)}
    {initial : Set ((Fin k → Col I (PairIndex I)) → ℤ)}
    {p b : ℕ} {j q : ℕ → ℕ} {pool : ℕ → Finset ℕ} (hb : 0 < b)
    (hs : ∀ᶠ r in atTop, DenseSelectedAt e (tensorPower k (rawFrame u v₀ mark))
      initial k p b (d^k) r (j r) (q r) (pool r))
    (hk : 2 ≤ k) {a : ℝ} (ha : 0 < a) (hchoose : b = 100*(d^k)*k) (ha'₀ : a = 1/(b:ℝ)) (C z exponent B₁ : ℝ) (d₀ : ℕ)
    (hpos : 0 ≤ B₁) (he : 3*(10*z)+4 ≤ exponent) (hz : 2*((k:ℝ)+65) ≤ z) (hz' : ((d₀+10:ℕ):ℝ) ≤ 10*z) :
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
      let Wmax := (2:ℝ)^((m:ℝ)*R^((d₀+10:ℕ):ℝ))
      let tol := (2:ℝ)^(-3*precision a m D)
      let M := fun _ : Fin k => curveBoxBasis h u v₀ mark cross
      let direction := pureCoordinates k (jetDirection I (PairIndex I) ℂ ∘ h)
      ∃ (w : ℕ) (A : Matrix (Fin k → Col I (PairIndex I)) (Fin w) ℤ)
        (B : Matrix (Fin w) (Fin k → Col I (PairIndex I)) ℤ),
      0 < w ∧ w ≤ d^k ∧ B * A = 1 ∧ (∀ i y, |A y i| ≤ (2:ℤ)^Scales.count b r (j r)) ∧
      equationSpace ℚ F = Submodule.span ℚ (Set.range fun i => fun y => (A y i : ℚ)) ∧
      (Q484.Criterion.ColumnMap N A).range = (integralSolutions F).toAddSubgroup.map (reduceIntegral N) ∧
      ∀ (enum : Fin (d^k) ≃ (Fin k → Col I (PairIndex I))),
      let k₃ := k*(⌈X m^3⌉₊*d)
      let m₁ := d^k*⌈X m^3⌉₊^k
      let s := gridS k m
      ∀ [NeZero N] [Nonempty β] {K K₀ : Type} [Field K₀] [NumberField K₀]
        [Field K] [NumberField K] [Algebra K₀ K] [IsScalarTower ℚ K₀ K]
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
      S₀.index = m ∧ ¬ p ∣ m ∧
      (∀ [Fintype S₀], sampledBounds (tensorPower k (rawFrame u v₀ mark)) m k N S₀) ∧
      ∀ (σ : (K ≃ₐ[K₀] K) →* CoordinateAut (Fin k → Col I (PairIndex I)) N)
        (e₀ : ℤ), Nonempty (ActualColumnImage I k e₀ P hd σ) →
      ∀ (g : K ≃ₐ[K₀] K), let t := Scales.count b r (j r); let y := window b r (j r); 0 < t → 0 < y → (∀ l ∈ P, y ≤ l) →
      complementEvent (fun l : ↥P => reducedEquationLattice l.val F) W hc
        (fun l => reduceRepresentation (hd l) σ) t g f →
      let Sg := S₀.map (σ g).toAddEquiv.toAddMonoidHom
      g ≠ 1 ∧ Sg.index = m ∧ y^t ≤ (Sg ⊔ (Q484.Criterion.ColumnMap N A).range).index ∧
      let P₁ := ↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)
      let W₀ := (P₁ → ZMod N) × (Fin k × β → JetIndex d J₀)
      ∀ (t₀ : Fin (m₁*s) × Bool) (τ : K →ₐ[ℚ] ℂ) (Z : Ξ → Matrix X₀ X₀ K)
        (model : BoxStageInput (k := k₃) (m := m) (J := J) (J₀ := J₀) (G := G)
          (Equiv.arrowCongr (Equiv.refl (Fin k)) h) Sg P₀ (orbitEmbedding τ g).toRingHom
          M direction side ⌈R⌉₊ tol Z Wmax)
        (corr : Matrix X₀ X₀ K)
        (hcorr : ((1-corr).rank:ℝ)*R^29 ≤ Fintype.card X₀*B₁)
        {H : ℕ} (idx : ((Fin k₃ → Fin N) × (W₀ × JetIndex (fullᶜ).card J)) ≃ Fin H)
        {W₂ : Type} [Fintype W₂] (idx₂ : ((Fin k → Fin N) × (W₂ × JetIndex (fullᶜ).card J)) ≃ Fin H),
      Fintype.card W₀ * N^k₃ = Fintype.card W₂ * N^k →
      0 < H → H*N^m₁ ≤ 2^(auxU k m/2) → Fintype.card X₀ = H*N^m₁ →
      ∀ {b₀ : ℕ}, 0 < b₀ → (Fin b₀ ≃ sliceData H m₁ N s) →
      ∀ digits : Fin (m₁*s) × Bool → ℤ → List Ξ,
      (∀ t z, (digits t z).length ≤ k*(3*2^k)) →
      (∀ t z, ∀ y ∈ digits t z, ∃ l, boundedLetter m l ∧ (t,l) = y) →
      let x := gridY m
      let budget := (m:ℝ)*R^exponent
      let prec := precision a m D
      let height := prec+3*(m:ℝ)^10
      let rank := coordinateRank H m₁ N s x ((Fintype.card X₀ : ℝ)/R^10)
      ∃ cap : ℕ, ∃ v : OrbitLetters τ g x (fun a => Z a * corr) digits,
        0 ≤ v.U ∧ v.U ≤ 2^(height/3) ∧ 0 ≤ v.V ∧ v.V ≤ 2^(height/3) ∧
        0 ≤ v.matrixSize ∧ v.matrixSize ≤ 2^budget ∧ v.digitSize ≤ 2^budget ∧
        v.digitError ≤ 2^(-(7/4:ℝ)*prec) ∧
        (∀ t z, ((digits t z).map fun a => (v.error a).rank).sum ≤ cap ∧
          (if (digits t z).isEmpty then Fintype.card ((v.H × v.A) × v.I) - Fintype.card X₀ else 0) +
          ((digits t z).map v.cost).sum ≤ cap) ∧
        LetterVolume (m₁*s) b₀ (auxU k m) (Fintype.card v.A) (Fintype.card v.I)
          (Fintype.card v.H) (rank + (waveIndices x).card * (cap+cap)) := by
  have hd₀ : 0 < d := Fin.pos (h.symm .scalar)
  have scale := curveBoxScales hb hs
  filter_upwards [curveBoxEvent h u v₀ hu hv mark cross hb hs hk ha C z d₀ hz hz',
    boxResolvedLocal scale hd₀ hk B₁ hpos C (10*z) a exponent (by linarith) ha he,
    curveBoxProduct (κ := Fin k → Col I (PairIndex I)) (pow_pos hd₀ k) (by omega : 0 < k) hchoose
      (hs.mono fun _ h => h.stage)] with r event loc hproduct
  intro F P m D N R β J J₀ side Wmax tol M direction
  obtain ⟨w,A,B,hw,hw',hBA,hA,hQ,hmod,res⟩ := event
  refine ⟨w,A,B,hw,hw',hBA,hA,hQ,hmod,?_⟩
  intro enum k₃ m₁ s hn ne K K₀ _ _ _ _ _ _ P₀ _ _ G full X₀ Ξ primes haux hd W hc f S₀
  obtain ⟨hi,hnp,hbnd,run⟩ := res enum (T := Fin (m₁*s) × Bool) (K := K) (k₃ := k₃) P₀ haux hd W hc f
  refine ⟨hi,hnp,hbnd,?_⟩
  intro σ e₀ hσ g t y ht hy hl hev Sg
  obtain ⟨hne,hindex,hsize,finish⟩ := run σ e₀ hσ g t y ht hy hl hev
  refine ⟨hne,hindex,hsize,?_⟩
  intro P₁ W₀ t₀ τ Z model corr hcorr H idx W₂ _ idx₂ heq hH hsize₀ hX₀ b₀ ha₀ data digits hlen hm
  have hbound := (hproduct A B hw' hBA hA enum).2 _ hsize
  rw [← ha'₀] at hbound
  have res' := finish t₀ Z (orbitEmbedding τ g).toRingHom model
  have part := loc w hw hw' (G := G) (K := K) (F := K₀) (ι := Fin k → Col I (PairIndex I))
    Sg A enum P₀ B hBA τ g Z digits hm res' corr (power := 29) (by decide)
  have ranked := part (H₀ := H) (liftCorrectionRank corr (R^29) (Fintype.card X₀*B₁) hcorr)
  have idxOne := ranked (W₂ := W₂) idx
  have second := idxOne idx₂
  have sized := second heq hH hsize₀
  have numbered := sized hX₀ ha₀ data hlen
  have fitted := numbered hbound
  exact liftOrbitLetters τ g H N b₀ (auxU k m) (gridY m) R ((m:ℝ)*R^exponent)
    (precision a m D) (precision a m D + 3*(m:ℝ)^10) Z corr digits fitted
end Q484.JointCrystal
