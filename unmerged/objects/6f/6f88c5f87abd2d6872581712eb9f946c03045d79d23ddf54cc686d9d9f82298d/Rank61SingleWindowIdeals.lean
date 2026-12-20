import Q484.HeightFull.Rank61SingleActualIdeals
import Q484.SignedFull.DirectPsiChainNodeCost
import Q484.SingleCrystal.ChainNodeReal
import Q484.JointCrystal.ManyNodeAwayUniform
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


open Q484.Height.MarkedUnit Real
attribute [local instance] modeLabelsFintype

open Q484.HeightGrid Q484.Smooth
theorem rank61SingleWindowIdeals {K : Type} [Field K] [NumberField K]
    (g₂ g₃ : Bool → K) (u t : ∀ i, WindowLabels i → K)
    (Baway Daway : ℝ) (hBa : 0 ≤ Baway) (hDa : 0 ≤ Daway)
    (p : ℕ) (C B H C₁ C₀ Crow : ℝ)
    (hc : 0 ≤ C) (hb : 0 ≤ B) :
    ∃ M' : ℕ, 0 < M' ∧ ∀ R₀ : ℕ, 0 < R₀ → M' ∣ R₀ →
    ∃ Caway : ℝ, 0 ≤ Caway ∧
    ∀ {F L Z A₀ A₁ : Type} [Field F] [NumberField F]
    [Algebra K F] [NontriviallyNormedField L] [CharZero L]
    [Algebra K L] [IsUltrametricDist L] [CompleteSpace L]
    [AddCommGroup Z] [AddCommGroup A₀] [AddCommGroup A₁]
    [DistribMulAction (F ≃ₐ[K] F) Z] [DistribMulAction (F ≃ₐ[K] F) A₀]
    [DistribMulAction (F ≃ₐ[K] F) A₁]
    {N : ℕ} [NeZero N]
    (idx : Fin d ≃ Col I (PairIndex I))
    [Fact p.Prime] [NormedAlgebra ℚ_[p] L] (cop : ¬p ∣ N)
    (place : Ideal (𝓞 K)) [place.IsMaximal] [place.LiesOver (Ideal.span {(p : ℤ)})]
    (σ : ↥(primesOverFinset place (𝓞 F)) → (F →ₐ[K] L))
    (hs : ∀ t a, ‖σ t a‖ = ‖algebraMap F (receiveField F p place t) a‖)
    (P₀ Q : Z) (hQ : N • Q = P₀) (basis : killedBy N Z ≃+ TorsionCoords I N)
    (β₀ : killedBy N A₀ ≃+ ZMod N × ZMod N) (β₁ : killedBy N A₁ ≃+ ZMod N × ZMod N)
    (base : I → Z →+ A₁)
    (proj : ∀ z : killedBy N Z, ∀ i, base i z.val = (β₁.symm ((basis z).1 i)).val)
    (M : Bool → WeierstrassCurve F) [∀ i, (M i).IsElliptic]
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
    (hn : ∀ i j, (2:ℕ) • φ₁ (mark i j) ≠ 0)
    (hu : ∀ i j, markedX (φ₁ (mark i j)) = algebraMap K F (u i j))
    (ht : ∀ i j, markedY (φ₁ (mark i j)) = algebraMap K F (t i j))
    (hp : (p:ℝ)^12 ≤ Real.exp C)
    (fixed : ∀ i v j, ‖σ v (algebraMap K F (curveCoefficient (K:=fun _ : Unit => Empty)
      (fun _ => g₂ i) (fun _ => g₃ i) (fun _ j => j.elim) (fun _ j => j.elim) j))‖ ≤ Real.exp C)
    (marksBound : ∀ i v j, ‖σ v (algebraMap K F (curveCoefficient (K:=fun _ : Unit => WindowLabels i)
      (fun _ => g₂ true) (fun _ => g₃ true) (fun _ => u i) (fun _ => t i) j))‖ ≤ Real.exp C)
    (vec : ZMod N → Z → (Fin 2 → A₀) → (Fin 2 → A₁) → Idx → F)
    (aux : ∀ i, WindowLabels i → Fin 3 → A₁)
    {T : ∀ i, WindowLabels i → Type} [∀ i j, AddCommGroup (T i j)]
    (pr : ∀ i j, T i j →+ A₁) (κ : ∀ i j, (pr i j).ker ≃+ Additive Fˣ)
    (sec : ∀ i j, A₁ → T i j) (hsec : ∀ i j a, pr i j (sec i j a) = a)
    (lift : ∀ i j, Z →+ T i j)
    (Ω₀ Ω : Matrix (Fin 2) (Fin 2) ℂ) (βbase : I → Fin 2 → ℂ) (γ : PairIndex I → ℂ)
    (charts : Idx → EllipticChart (Labels WindowLabels)) (periods : Idx → FW.Periods)
    (imag : K) (g : Idx → K) (Y : ∀ i, Labels WindowLabels i → K) (τ : F →ₐ[ℚ] ℂ)
    {q D₀ : ℕ} 
    {pole : ℕ} (hpole : Fintype.card Blk*pole*q ≤ N^2)
    (hq : Fintype.card Blk*(1+15*(∑ i, Fintype.card (WindowLabels i))+D₀)*q ≤ N^2)
    ,
    let tor := fun (r : ZMod N) z (_ : Fin 2 → A₀) (b : Fin 2 → A₁) =>
      hpMarkedTor pr κ sec hsec (fun i j => lift i j) r z (fun _ => b)
    ChainDoubleInput P₀ Q hQ basis β₀ β₁ idx Ω₀ Ω βbase γ charts periods imag g Y
      (markedShort (g₂ false) (g₃ false)) (markedShort (g₂ true) (g₃ true))
      (fun z i => base i z) mark φ₀ φ₁ vec tor τ →
    ∀ (marked : InfinitePlace F → I → A₁ → Prop)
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
    let blockMap := manyNodeReceiveBlock I
    let ok := manyNodeDoubleRows P₀ Q hQ basis β₀ β₁ idx
      (manyNodeDoubleGood (fun z i => base i z) mark)
    let a := manyNodeDoubleRows P₀ Q hQ basis β₀ β₁ idx
      (manyNodeDoublePhysical (markedShort (g₂ false) (g₃ false)) (markedShort (g₂ true) (g₃ true))
        (fun z i => base i z) mark φ₀ φ₁ vec tor)
    (∀ (bad : ↥recv → Blk → ZMod N → Finset (Fin 2 → ZMod N)),
      (∀ v y, ok y → ∀ i, curveBoxPair idx (blockMap i) y ∉ bad v (blockMap i) (y (idx.symm .scalar)) →
        ‖emb v ((a y).W i)‖ ≤ (p:ℝ)^12) →
      ∀ v y, ok y → ∀ i, curveBoxPair idx (blockMap i) y ∉ bad v (blockMap i) (y (idx.symm .scalar)) →
        ‖emb v ((a y).B i)‖ ≤ Real.exp B) →
    (∃ bad : ↥recv → Blk → ZMod N → Finset (Fin 2 → ZMod N),
      (∀ v b r, (bad v b r).card ≤ D₀) ∧
      ∀ v y, ok y → ∀ i, curveBoxPair idx (blockMap i) y ∉ bad v (blockMap i) (y (idx.symm .scalar)) →
        ∀ j, ‖emb v ((a y).Y i j)‖ ≤ Real.exp H ∧ ‖emb v (((a y).Y i j)⁻¹)‖ ≤ Real.exp H) →
    (∀ y, jointEnvelope (fun w => ∃ i, ratio (point (ok y) (a y)) i = w) (Crow*(1+Real.log N))) →
    ∀ (b δ : FinitePlace F → ℝ) , (∀ v, 0 ≤ b v) → (∀ v, 0 ≤ δ v) →
    (∀ s, coefficientCost s b (fun _ => 0) ≤ Baway*(1+log (R₀*N:ℕ))) → (∀ s, coefficientCost s δ (fun _ => 0) ≤ Daway) →
    let R := fun v : FinitePlace F => exp (2*log ((v ((R₀*N:ℕ):F))⁻¹))
    let X := fun a => markedX (φ₁ a)
    let X₀ := fun a => markedX (φ₀ a)
    let torAway := hpMarkedTor pr κ sec hsec (fun i k => lift i k)
    (∀ v ∉ recv, ∀ y : Fin d → ZMod N,
      let r := y (idx.symm .scalar)
      let dec := curveModelDecode N P₀ Q hQ basis β₀ β₁ (y ∘ idx.symm)
      let z := curveModelMarked N P₀ dec.1
      let a := fun j => (dec.2.1 j).val
      let t := fun j => (dec.2.2 j).val
      N • z = r.val • P₀ → (∀ j, N • a j = 0) → (∀ j, N • t j = 0) →
      (∀ i, (fun z i => base i z) z i ≠ 0 ∧ v (X ((fun z i => base i z) z i)) ≤ R v) →
      (∀ i j, ∀ w ∈ slopeWindow (mark i j) (aux i j), (fun z i => base i z) z i + w ≠ 0 ∧ v (X ((fun z i => base i z) z i + w)) ≤ R v) →
      (∀ j, t j ≠ 0 ∧ v (X (t j)) ≤ R v) → (∀ j, a j ≠ 0 ∧ v (X₀ (a j)) ≤ R v) →


      ∀ i, v (vec r z a t i) ≤ exp (b v)) →
    (∀ v ∉ recv, ∀ y : Fin d → ZMod N,
      let z := hpOrbitInput Q basis β₁ idx (Multiplicative.ofAdd y)
      Good ((fun z i => base i z) z.2.1) mark →
      (∀ i k, ∀ x ∈ slopeWindow (mark i k) (aux i k), (fun z i => base i z) z.2.1 i+x ≠ 0 →
        v (X ((fun z i => base i z) z.2.1 i+x)) ≤ R v) →
      ∀ i k, let t := torAway z.1 z.2.1 z.2.2 i k
             log (max 1 (max (v t) (v (t⁻¹)))) ≤ 66*δ v+14*log ((v ((R₀*N:ℕ):F))⁻¹)) →
    ∀ {n m : ℕ} [NeZero m] {V : Type} (e : Fin n ≃ SingleCol I (PairIndex I))
      (t₀ : Fin (N^2) ↪ ZMod N × ZMod N) (raw : (Fin d → ZMod N) → V → F),
    (∀ y, ok y → ∀ j, ∃ k, ratio (point (ok y) (a y)) k = raw y j) →
    ∀ c : ℕ, 0 < q → c ≤ m^2 → 1 ≤ c → 3 * (m^2*m^2) < N^2 →
    3 * ((((receivingPlaces F place).card + Fintype.card (InfinitePlace F)) *
      Fintype.card (Fin n → ZMod N)) * (m^2).choose c) < q^c → (Fintype.card Blk + 15 * ∑ i, Fintype.card (WindowLabels i)) ≤ c →
    let lifted := fun x : Fin n → ZMod N => x ∘ e.symm ∘ collapseCol ∘ idx
    let sample := univ.map (rank61SingleSample e t₀)
    let pt := fun y => if ok (lifted y) then raw (lifted y) else 0
    ∃ b : FinitePlace F → ℝ, (∀ v, 0 ≤ b v) ∧
      (∀ st, coefficientCost st b (fun _ => 0) ≤ Caway*(1+Real.log N)) ∧
    ∃ (S : Finset (Fin n → ZMod N)) (bad : FinitePlace F → Finset (Fin n → ZMod N)) (bad' : InfinitePlace F → Finset (Fin n → ZMod N)) (D₀ : (Fin n → ZMod N) → Ideal (𝓞 F)) (L₀ : Ideal (𝓞 F)),
      S ⊆ sample ∧ S.card = m^2 ∧ (∀ v (x : Fin n → ZMod N), (S.filter fun y => x+y ∈ bad v).card ≤ c) ∧
      (∀ v (x : Fin n → ZMod N), (S.filter fun y => x+y ∈ bad' v).card ≤ c) ∧
      (∀ (v : ↥recv) y, y ∉ bad v.val → ∀ j,
        ‖algebraMap F (receiveField F p place ((receivingIndex F place).symm v)) (pt y j)‖ ≤ Real.exp cost) ∧
      (∀ v ∉ recv, ∀ y, y ∉ bad v → ∀ j, v (pt y j) ≤ Real.exp (b v)) ∧
      (∀ (w : InfinitePlace F) y, y ∉ bad' w → ∀ j, ‖w.embedding (pt y j)‖ ≤ Real.exp (max C₁ C₀*(1+Real.log N))) ∧
      (∀ y, D₀ y ≠ ⊥) ∧ L₀ ≠ ⊥ ∧ (∀ y, normalizedLogNorm (D₀ y) ≤ Crow*(1+Real.log N)) ∧
      normalizedLogNorm L₀ ≤ Caway*(1+Real.log N) ∧ (∀ y j, IdealClears (D₀ y) (pt y j)) ∧
      (∀ v ∉ recv, ∀ y, y ∉ bad v → emultiplicity v.maximalIdeal.asIdeal (D₀ y) ≤
        emultiplicity v.maximalIdeal.asIdeal L₀) ∧
      ∀ y, jointEnvelope (fun z => ∃ j, pt y j = z) (Crow*(1+Real.log N)) := by
  obtain ⟨M',hm,runAway⟩ := manyNodeAwayUniform (J:=upperMarks (I:=I))
    (g₂ false) (g₃ false) (g₂ true) (g₃ true) (marks u) (marks t) Baway Daway hBa hDa
  refine ⟨M',hm,?_⟩
  intro R₀ hR hdiv
  obtain ⟨Caway,hw,outside⟩ := runAway R₀ hR hdiv
  refine ⟨Caway,hw,?_⟩
  intro F L Z A₀ A₁ _ _ _ _ _ _ _ _ _ _ _ _ _ _ N _ idx _ _ cop place _ _ σ hsσ
    P₀ Q hQ basis β₀ β₁ base proj M _ _ h1 h2 h3 h4 h6 a1 a2 a3 a4 a6 φ₀ φ₁ inj₀ inj₁
    mark hn hu ht hp fixed marksBound vec aux T _ pr κ sec hsec lift Ω₀ Ω βbase γ charts periods imag g Y τ
    q D₀ pole hpole hq tor input marked moving fixedArch hm' hmove hf archRaw recv emb cost blockMap ok a
    vector torus row b δ hb' hδ cb cδ R X X₀ torAway vb tb
  let baseMap : Z →+ (I → A₁) := {
    toFun := fun z i => base i z
    map_zero' := by funext i; exact map_zero (base i)
    map_add' := by intro z y; funext i; exact map_add (base i) z y }
  have compat : ∀ z, (basis z).1 = coordinateKilledBy N I β₁ (torsionProjection N baseMap z) := by
    intro z
    funext i
    apply β₁.symm.injective
    change β₁.symm _ = β₁.symm (β₁ _)
    rw [AddEquiv.symm_apply_apply]
    exact Subtype.ext (proj z i).symm
  have away := outside idx P₀ Q hQ basis β₀ β₁ baseMap compat mark aux φ₀ φ₁ inj₀ inj₁ hn hu ht
    vec pr κ sec hsec lift recv b δ hb' hδ cb cδ vb tb

  intro n m _ V e t₀ raw sub c hq₀ hc₁ hc₂ hp₁ ht₁ hc₃
  exact rank61SingleActualIdeals (m:=m) p C B H C₁ C₀ Crow Caway hc hb _ idx cop place σ hsσ P₀ Q hQ basis β₀ β₁ base proj g₂ g₃ M
    h1 h2 h3 h4 h6 a1 a2 a3 a4 a6 φ₀ φ₁ inj₀ inj₁ mark u t hn hu ht hp fixed marksBound vec tor
    hpole hq marked moving fixedArch hm' hmove hf archRaw vector torus row away e t₀ raw sub c hq₀ hc₁ hc₂ hp₁ ht₁ hc₃
#print axioms rank61SingleWindowIdeals
end Q484.JointCrystal
