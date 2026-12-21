import Q484.SingleCrystal.ChainNodeActualBounds
noncomputable section
namespace Q484.Height
open Q484.QuantTheta Q484.Mixed Q484.CompareFull Q484.Main Q484.Arch Q484.Smooth Q484.Readout Q484.FourierCut Q484.ChartPhysical
open Q484.HeightFull MvPolynomial Filter Topology
open scoped Classical Matrix
set_option maxHeartbeats 11000000
set_option maxRecDepth 16384
set_option backward.isDefEq.respectTransparency false
open Q484.Scales MarkedProjection ComplexFactor


open Q484.PositiveSection Q484.Crystal Q484.JointCrystal
open Q484.Upper Q484.Stopping Q484.Corners Q484.Compression Q484.Criterion Q484.Tensor WeierstrassCurve.Affine
attribute [local instance] modeLabelsFintype
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 40000
variable {I L : Type} [Fintype I] [LinearOrder I] [Fintype (Col I (PairIndex I))]
    [DecidableEq (Col I (PairIndex I))] [Field L] [NumberField L] {d : ℕ}

    (f : Col I (PairIndex I) ≃ Fin d)
    (E₀ : I ⊕ (Bool × Fin 2) → EllipticChart (Labels (upperMarks (I := I))))
    (Ω₀ Ω₁ : Matrix (Fin 2) (Fin 2) ℂ) (βbase : I → Fin 2 → ℂ) (γ₀ : PairIndex I → ℂ)
set_option quotPrecheck false
local notation "Lab" => Labels (upperMarks (I := I))
local notation "e" => ((modeColumns I).trans f)
local notation "s" => (columnFlip ∘ f.symm)
local notation "M₁" => (manyNodeSplitBasis f Ω₀ Ω₁ βbase γ₀ (manyNodeFrameCross (fun i j => (E₀ i).ζ ((E₀ i).q i j)) (fun i j => (E₀ i).q i j)))
open Q484.MovingCompare
local notation "P₁" => (manyNodeSplitPeriods f Ω₀ Ω₁ βbase γ₀)
open Q484.Local Q484.AddChange NumberField Finset
open scoped NumberField
def ChainNodeCostBounds (p : ℕ) (Cr : ℝ) {K : Type} [Field K] [NumberField K] {N : ℕ} [NeZero N]
    (q awayCount : ℕ) (x Csample : ℝ) (recv : Finset (FinitePlace K))
    (coord : (Fin d → ZMod N) → Unit × MarkedProjection.P Lab → K) : Prop :=
    ∃ (Acoord B₀ B₁ H : ℝ)
    (accept : ↥recv → (Fin d → ZMod N) → Prop) (arch : InfinitePlace K → (Fin d → ZMod N) → Prop)
    (bad : FinitePlace K → (CurveBoxBlock I) → ZMod N → Finset (Fin 2 → ZMod N))
    (b₀ b₁ : FinitePlace K → ℝ),
    b₀ = receivingCost p Cr ∧ Cr ≤ Csample ∧
    (∀ v y, (univ.filter fun a => ¬ accept v (y + curveSampleEmbed (N:=N) f.symm a)).card * q ≤ Fintype.card ((CurveBoxBlock I) → (Fin 2 → ZMod N)) ) ∧
    (∀ v y, (univ.filter fun a => ¬ arch v (y + curveSampleEmbed (N:=N) f.symm a)).card * q ≤ Fintype.card ((CurveBoxBlock I) → (Fin 2 → ZMod N)) ) ∧
    (∀ y, jointEnvelope (fun z => ∃ i, coord y i = z) H ) ∧
    (∀ v y, arch v y → ∀ i, ‖v.embedding (coord y i)‖ ≤ Real.exp Acoord ) ∧
    (∀ v ∉ recv, ∀ r, ∑ b, (bad v b r).card ≤ awayCount ) ∧
    (∀ st, coefficientCost st b₀ (fun _ => 0) ≤ B₀ ) ∧
    (∀ st, coefficientCost st b₁ (fun _ => 0) ≤ B₁ ) ∧
    (∀ (v : ↥recv) y, accept v y → ∀ i, v.val (coord y i) ≤ Real.exp (b₀ v.val) ) ∧
    (∀ v ∉ recv, ∀ y, curveBoxChartKeep f.symm (bad v) y → ∀ i, v (coord y i) ≤ Real.exp (b₁ v) ) ∧
    (∀ v, 0 ≤ b₀ v) ∧ (∀ v, 0 ≤ b₁ v) ∧
    let maxCost := Csample * (1 + Real.log N + ((⌈x^31⌉₊^2 : ℕ).choose 2 : ℝ))
    0 ≤ Acoord ∧ Acoord ≤ maxCost ∧ B₀+B₁ ≤ maxCost + Real.log N ∧ 0 ≤ H ∧ H ≤ maxCost

theorem ChainNodeCostBounds.forget {K : Type} [Field K] [NumberField K] {N : ℕ} [NeZero N]
    {p q awayCount : ℕ} {Cr x Csample : ℝ} {recv : Finset (FinitePlace K)}
    {coord : (Fin d → ZMod N) → Unit × MarkedProjection.P Lab → K}
    (h : ChainNodeCostBounds f p Cr q awayCount x Csample recv coord) :
    ChainNodeBounds f q awayCount x Csample recv coord := by
  obtain ⟨A,B,D,H,acc,arch,bad,b₀,b₁,_,_,rest⟩ := h
  exact ⟨A,B,D,H,acc,arch,bad,b₀,b₁,rest⟩
theorem chainNodeCostMerge (p : ℕ) (Ca Cr Caway C₁ C₀ : ℝ)
    (ha : 0 ≤ Ca) (hr : 0 ≤ Cr) (hw : 0 ≤ Caway) (h₁ : 0 ≤ C₁) (h₀ : 0 ≤ C₀) :
    ∃ Csample : ℝ, 0 ≤ Csample ∧
    ∀ {K : Type} [Field K] [NumberField K] {N : ℕ} [NeZero N]
      (f : Col I (PairIndex I) ≃ Fin d) (q awayCount : ℕ) (x : ℝ)
      (recv : Finset (FinitePlace K))
      (coord : (Fin d → ZMod N) → Unit × MarkedProjection.P Lab → K)
      (b₀ : FinitePlace K → ℝ) (heq : b₀ = receivingCost p Cr),
    (∃ accept : ↥recv → (Fin d → ZMod N) → Prop,
      (∀ v y, (univ.filter fun a => ¬ accept v (y + curveSampleEmbed (N:=N) f.symm a)).card * q ≤
        Fintype.card ((CurveBoxBlock I) → (Fin 2 → ZMod N))) ∧
      (∀ v, 0 ≤ b₀ v) ∧ (∀ st, coefficientCost st b₀ (fun _ => 0) ≤ Cr) ∧
      ∀ (v : ↥recv) y, accept v y → ∀ i, v.val (coord y i) ≤ Real.exp (b₀ v.val)) →
    (∃ arch : InfinitePlace K → (Fin d → ZMod N) → Prop,
      (∀ v y, (univ.filter fun a => ¬ arch v (y + curveSampleEmbed (N:=N) f.symm a)).card * q ≤
        Fintype.card ((CurveBoxBlock I) → (Fin 2 → ZMod N))) ∧
      ∀ v y, arch v y → ∀ i, ‖v.embedding (coord y i)‖ ≤ Real.exp (Ca*(1+Real.log N))) →
    (∀ y, jointEnvelope (fun z => ∃ i, coord y i = z)
      (C₁*(1+Real.log N)+C₀*(1+Real.log N))) →
    (∃ b₁ : FinitePlace K → ℝ, (∀ v, 0 ≤ b₁ v) ∧
      (∀ st, coefficientCost st b₁ (fun _ => 0) ≤ Caway*(1+Real.log N)) ∧
      ∃ bad : FinitePlace K → CurveBoxBlock I → ZMod N → Finset (Fin 2 → ZMod N),
        (∀ v r, ∑ b, (bad v b r).card ≤ awayCount) ∧
        ∀ v ∉ recv, ∀ y, curveBoxChartKeep f.symm (bad v) y → ∀ i,
          v (coord y i) ≤ Real.exp (b₁ v)) →
    ChainNodeCostBounds f p Cr q awayCount x Csample recv coord := by
  let C := max (max Ca (Cr+Caway)) (C₁+C₀)
  have ac : Ca ≤ C := (le_max_left _ _).trans (le_max_left _ _)
  have fc : Cr+Caway ≤ C := (le_max_right _ _).trans (le_max_left _ _)
  have rc : C₁+C₀ ≤ C := le_max_right _ _
  have hc := ha.trans ac
  refine ⟨C,hc,?_⟩
  intro K _ _ N _ f q awayCount x recv coord b₀ heq receive infinite row outside
  obtain ⟨accept,hacc,hb₀,cost₀,hrecv⟩ := receive
  obtain ⟨arch,harch,archBound⟩ := infinite
  obtain ⟨b₁,hb₁,cost₁,bad,cut,away⟩ := outside
  refine ⟨_,Cr,_,_,accept,arch,bad,b₀,b₁,heq,(le_add_of_nonneg_right hw).trans fc,hacc,harch,row,archBound,
    fun v _ r => cut v r,cost₀,cost₁,hrecv,away,hb₀,hb₁,?_⟩
  intro maxCost
  have hn := Real.log_nonneg (show 1 ≤ (N:ℝ) by exact_mod_cast NeZero.pos N)
  have hl : 0 ≤ 1+Real.log N := by positivity
  have bound : C*(1+Real.log N) ≤ maxCost :=
    mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (Nat.cast_nonneg _)) hc
  refine ⟨mul_nonneg ha hl,(mul_le_mul_of_nonneg_right ac hl).trans bound,?_,
    add_nonneg (mul_nonneg h₁ hl) (mul_nonneg h₀ hl),?_⟩
  · have h := (mul_le_mul_of_nonneg_right fc hl).trans bound
    linarith [mul_nonneg hr hn]
  · rw [← add_mul]
    exact (mul_le_mul_of_nonneg_right rc hl).trans bound

end Q484.Height
namespace Q484.JointCrystal
open Q484.Height Q484.HeightFull Q484.Crystal Q484.Height.MarkedProjection
open Q484.Local Q484.Division WeierstrassCurve.Affine NumberField Finset IsDedekindDomain
open Q484.Upper Q484.AddChange Q484.Height.ComplexFactor
open scoped Classical NumberField
set_option maxHeartbeats 6500000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
variable {I : Type} [LinearOrder I] [Fintype I]
    [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))] {d : ℕ}
local notation "WindowLabels" => (upperMarks (I:=I))
local notation "NoLabels" => (fun _ : Fin 2 => Empty)
local notation "Blk" => CurveBoxBlock I
local notation "Idx" => I ⊕ (Bool × Fin 2)

theorem chainNodeActualCostBounds (p : ℕ) (C B H C₁ C₀ Crow Caway : ℝ)
    (hc : 0 ≤ C) (hb : 0 ≤ B) (ha : 0 ≤ C₁) (hr : 0 ≤ Crow) (hw : 0 ≤ Caway) :
    ∃ Csample : ℝ, 0 ≤ Csample ∧
    ∀ {F K L Z A₀ A₁ : Type} [Field F] [NumberField F]
    [Field K] [NumberField K] [Algebra K F] [NontriviallyNormedField L] [CharZero L]
    [Algebra K L] [IsUltrametricDist L] [CompleteSpace L]
    [AddCommGroup Z] [AddCommGroup A₀] [AddCommGroup A₁]
    {N : ℕ} [NeZero N] (x : ℝ) (awayCount : ℕ)
    (idx : Fin d ≃ Col I (PairIndex I))
    [Fact p.Prime] [NormedAlgebra ℚ_[p] L] (cop : ¬p ∣ N)
    (place : Ideal (𝓞 K)) [place.IsMaximal] [place.LiesOver (Ideal.span {(p : ℤ)})]
    (σ : ↥(primesOverFinset place (𝓞 F)) → (F →ₐ[K] L))
    (hs : ∀ t a, ‖σ t a‖ = ‖algebraMap F (receiveField F p place t) a‖)
    (P₀ Q : Z) (hQ : N • Q = P₀) (basis : killedBy N Z ≃+ TorsionCoords I N)
    (β₀ : killedBy N A₀ ≃+ ZMod N × ZMod N) (β₁ : killedBy N A₁ ≃+ ZMod N × ZMod N)
    (base : I → Z →+ A₁)
    (proj : ∀ z : killedBy N Z, ∀ i, base i z.val = (β₁.symm ((basis z).1 i)).val)
    (g₂ g₃ : Bool → K) (M : Bool → WeierstrassCurve F) [∀ i, (M i).IsElliptic]
    [∀ i, ((markedShort (g₂ i) (g₃ i)).baseChange F).IsElliptic]
    (h1 : ∀ i, ((markedShort (g₂ i) (g₃ i)).baseChange F).a₁ = 0)
    (h2 : ∀ i, ((markedShort (g₂ i) (g₃ i)).baseChange F).a₂ = 0)
    (h3 : ∀ i, ((markedShort (g₂ i) (g₃ i)).baseChange F).a₃ = 0)
    (h4 : ∀ i, ((markedShort (g₂ i) (g₃ i)).baseChange F).a₄ = -(M i).c₄/48)
    (h6 : ∀ i, ((markedShort (g₂ i) (g₃ i)).baseChange F).a₆ = -(M i).c₆/864)
    (a1 : ∀ i v, ‖σ v (M i).a₁‖ ≤ 1) (a2 : ∀ i v, ‖σ v (M i).a₂‖ ≤ 1)
    (a3 : ∀ i v, ‖σ v (M i).a₃‖ ≤ 1) (a4 : ∀ i v, ‖σ v (M i).a₄‖ ≤ 1)
    (a6 : ∀ i v, ‖σ v (M i).a₆‖ ≤ 1)
    (φ₀ : A₀ →+ Point ((markedShort (g₂ false) (g₃ false)).baseChange F))
    (φ₁ : A₁ →+ Point ((markedShort (g₂ true) (g₃ true)).baseChange F))
    (inj₀ : Function.Injective φ₀) (inj₁ : Function.Injective φ₁)
    (mark : ∀ i, WindowLabels i → A₁)
    (u t : ∀ i, WindowLabels i → K) (hn : ∀ i j, (2:ℕ) • φ₁ (mark i j) ≠ 0)
    (hu : ∀ i j, markedX (φ₁ (mark i j)) = algebraMap K F (u i j))
    (ht : ∀ i j, markedY (φ₁ (mark i j)) = algebraMap K F (t i j))
    (hp : (p:ℝ)^12 ≤ Real.exp C)
    (fixed : ∀ i v j, ‖σ v (algebraMap K F (curveCoefficient (K:=fun _ : Unit => Empty)
      (fun _ => g₂ i) (fun _ => g₃ i) (fun _ j => j.elim) (fun _ j => j.elim) j))‖ ≤ Real.exp C)
    (marksBound : ∀ i v j, ‖σ v (algebraMap K F (curveCoefficient (K:=fun _ : Unit => WindowLabels i)
      (fun _ => g₂ true) (fun _ => g₃ true) (fun _ => u i) (fun _ => t i) j))‖ ≤ Real.exp C)
    (vec : ZMod N → Z → (Fin 2 → A₀) → (Fin 2 → A₁) → Idx → F)
    (tor : ZMod N → Z → (Fin 2 → A₀) → (Fin 2 → A₁) → ∀ i, Labels WindowLabels i → F)
    {q D₀ : ℕ} 
    {pole : ℕ} (hpole : Fintype.card Blk*pole*q ≤ N^2)
    (hq : Fintype.card Blk*(1+15*(∑ i, Fintype.card (WindowLabels i))+D₀)*q ≤ N^2)
    (marked : InfinitePlace F → I → A₁ → Prop)
    (moving : InfinitePlace F → Fin 2 → A₁ → Prop)
    (fixedArch : InfinitePlace F → Fin 2 → A₀ → Prop)
    (hm : ∀ w i (x : A₁) (e : (Fin 2 → ZMod N) ≃ ZMod N × ZMod N),
      ∃ bad : Finset (Fin 2 → ZMod N), bad.card ≤ pole ∧ ∀ a ∉ bad, marked w i (x + (β₁.symm (e a)).val))
    (hmove : ∀ w j (x : A₁) (e : (Fin 2 → ZMod N) ≃ ZMod N × ZMod N),
      ∃ bad : Finset (Fin 2 → ZMod N), bad.card ≤ pole ∧ ∀ a ∉ bad, moving w j (x + (β₁.symm (e a)).val))
    (hf : ∀ w j (x : A₀) (e : (Fin 2 → ZMod N) ≃ ZMod N × ZMod N),
      ∃ bad : Finset (Fin 2 → ZMod N), bad.card ≤ pole ∧ ∀ a ∉ bad, fixedArch w j (x + (β₀.symm (e a)).val))
    (archRaw : ∀ (w : InfinitePlace F) (r : ZMod N) z (a : Fin 2 → A₀) (b : Fin 2 → A₁),
      N • z = r.val • P₀ → (∀ j, N • a j = 0) → (∀ j, N • b j = 0) →
      (∀ i, marked w i ((fun z i => base i z) z i)) → (∀ j, moving w j (b j)) → (∀ j, fixedArch w j (a j)) →
      let ok := manyNodeDoubleGood (fun z i => base i z) mark r z a b
      let u := gridPhysical (J:=Labels (upperMarks (I:=I))) (L:=F) (markedShort (g₂ true) (g₃ true)) r.val N (fun i => φ₁ (combined ((fun z i => base i z) z) (fun _ => b) i))
        (fun i j => φ₁ (marks mark i j)) (manyNodeMarkedVector (vec r z a b)) (tor r z a b)
      let v := gridPhysical (J:=NoLabels) (L:=F) (markedShort (g₂ false) (g₃ false)) r.val N (fun i => φ₀ (a i))
        (fun _ j => Empty.elim j) (fun i => vec r z a b (.inr (false,i))) (fun _ j => Empty.elim j)
      (∀ i, ‖w.embedding (ratio (point ok u) i)‖ ≤ Real.exp (C₁*(1+Real.log N))) ∧
      (∀ i, ‖w.embedding (ratio (point ok v) i)‖ ≤ Real.exp (C₀*(1+Real.log N)))),
    let recv := receivingPlaces F place
    let emb := fun v : ↥recv => σ ((receivingIndex F place).symm v)
    let cost := max (max (4*C) (Real.log ((p:ℝ)^12))) (max B H)
    let π := manyNodeReceiveBlock I
    let ok := manyNodeDoubleRows P₀ Q hQ basis β₀ β₁ idx
      (manyNodeDoubleGood (fun z i => base i z) mark)
    let a := manyNodeDoubleRows P₀ Q hQ basis β₀ β₁ idx
      (manyNodeDoublePhysical (markedShort (g₂ false) (g₃ false)) (markedShort (g₂ true) (g₃ true))
        (fun z i => base i z) mark φ₀ φ₁ vec tor)
    (∀ (bad : ↥recv → Blk → ZMod N → Finset (Fin 2 → ZMod N)),
      (∀ v y, ok y → ∀ i, curveBoxPair idx (π i) y ∉ bad v (π i) (y (idx.symm .scalar)) →
        ‖emb v ((a y).W i)‖ ≤ (p:ℝ)^12) →
      ∀ v y, ok y → ∀ i, curveBoxPair idx (π i) y ∉ bad v (π i) (y (idx.symm .scalar)) →
        ‖emb v ((a y).B i)‖ ≤ Real.exp B) →
    (∃ bad : ↥recv → Blk → ZMod N → Finset (Fin 2 → ZMod N),
      (∀ v b r, (bad v b r).card ≤ D₀) ∧
      ∀ v y, ok y → ∀ i, curveBoxPair idx (π i) y ∉ bad v (π i) (y (idx.symm .scalar)) →
        ∀ j, ‖emb v ((a y).Y i j)‖ ≤ Real.exp H ∧ ‖emb v (((a y).Y i j)⁻¹)‖ ≤ Real.exp H) →
    (∀ y, jointEnvelope (fun w => ∃ i, ratio (point (ok y) (a y)) i = w) (Crow*(1+Real.log N))) →
    let separated := manyNodeDoubleRows P₀ Q hQ basis β₀ β₁ idx
      (manyNodeDoubleSeparated (markedShort (g₂ false) (g₃ false)) (markedShort (g₂ true) (g₃ true))
        (fun z i => base i z) mark φ₀ φ₁ vec tor)
    (∃ b : FinitePlace F → ℝ, (∀ v, 0 ≤ b v) ∧
      (∀ st, coefficientCost st b (fun _ => 0) ≤ Caway*(1+Real.log N)) ∧
      ∃ bad : FinitePlace F → CurveBoxBlock I → ZMod N → Finset (Fin 2 → ZMod N),
        (∀ v r, ∑ i, (bad v i r).card ≤ awayCount) ∧
        ∀ v ∉ recv, ∀ y, curveBoxChartKeep idx (bad v) y → ∀ i,
          v (separated y i) ≤ Real.exp (b v)) →
    ChainNodeCostBounds idx.symm p cost q awayCount x Csample recv (fun y => ratio (point (ok y) (a y))) := by
  let Cr := max (max (4*C) (Real.log ((p:ℝ)^12))) (max B H)
  have hcr : 0 ≤ Cr := hb.trans ((le_max_left _ _).trans (le_max_right _ _))
  obtain ⟨Csample,hs,merge⟩ := chainNodeCostMerge (I:=I) (d:=d) p (max C₁ C₀) Cr Caway Crow 0
    (ha.trans (le_max_left _ _)) hcr hw hr le_rfl
  refine ⟨Csample,hs,?_⟩
  intro F K L Z A₀ A₁ _ _ _ _ _ _ _ _ _ _ _ _ _ N _ x awayCount idx _ _ cop place _ _ σ hsσ
    P₀ Q hQ basis β₀ β₁ base proj g₂ g₃ M _ _ h1 h2 h3 h4 h6 a1 a2 a3 a4 a6 φ₀ φ₁ inj₀ inj₁
    mark u t hn hu ht hp fixed marksBound vec tor q D₀ pole hpole hq marked moving fixedArch
    hm hmove hf archRaw recv emb cost π ok a vector torus row separated outside
  have receive := chainReceiveCombined (J:=upperMarks (I:=I)) idx p cop place σ hsσ P₀ Q hQ basis β₀ β₁
    base proj g₂ g₃ M h1 h2 h3 h4 h6 a1 a2 a3 a4 a6 φ₀ φ₁ inj₀ inj₁ mark u t hn hu ht C hc hp
    fixed marksBound vec tor (H:=H) hb hq vector torus
  have arch := curveSampleArchMerge P₀ Q hQ basis β₀ β₁ idx
    (markedShort (g₂ false) (g₃ false)) (markedShort (g₂ true) (g₃ true))
    (fun z i => base i z) mark φ₀ φ₁ vec tor base (fun _ _ => rfl) proj hpole
    marked moving fixedArch hm hmove hf C₁ C₀ archRaw
  have away := chainNodeAwayMerge P₀ Q hQ basis β₀ β₁ idx
    (markedShort (g₂ false) (g₃ false)) (markedShort (g₂ true) (g₃ true))
    (fun z i => base i z) mark φ₀ φ₁ vec tor recv awayCount Caway outside
  exact merge idx.symm q awayCount x recv _ (receivingCost p Cr) rfl receive arch
    (by simpa only [zero_mul,add_zero] using row) away
#print axioms chainNodeActualCostBounds
end Q484.JointCrystal


end
