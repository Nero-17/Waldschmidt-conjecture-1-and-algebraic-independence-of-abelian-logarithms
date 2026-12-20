import Q484.HeightFull.Rank61SingleActualIdeals
import Q484.HeightFull.N7SampleOrbitDecode
noncomputable section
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

open Q484.HeightGrid Q484.Smooth Q484.Signed.Direct
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 60000
theorem n7DecodedIdeals23 (p : ℕ) (C B H C₁ C₀ Crow Caway : ℝ)
    (hc : 0 ≤ C) (hb : 0 ≤ B) :
    ∀ {F K L Z A₁ : Type} [Field F] [NumberField F]
    [Field K] [NumberField K] [Algebra K F] [NontriviallyNormedField L] [CharZero L]
    [Algebra K L] [IsUltrametricDist L] [CompleteSpace L]
    [AddCommGroup Z] [AddCommGroup A₁]
    {N : ℕ} [NeZero N] (awayCount : ℕ)
    (idx : Fin d ≃ Col I (PairIndex I))
    [Fact p.Prime] [NormedAlgebra ℚ_[p] L] (cop : ¬p ∣ N)
    (place : Ideal (𝓞 K)) [place.IsMaximal] [place.LiesOver (Ideal.span {(p : ℤ)})]
    (σ : ↥(primesOverFinset place (𝓞 F)) → (F →ₐ[K] L))
    (hs : ∀ t a, ‖σ t a‖ = ‖algebraMap F (receiveField F p place t) a‖)
    (P₀ Q : Z) (hQ : N • Q = P₀) (basis : killedBy N Z ≃+ TorsionCoords I N)
    (β₁ : killedBy N A₁ ≃+ ZMod N × ZMod N)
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
    (φ₀ : A₁ →+ Point ((markedShort (g₂ false) (g₃ false)).baseChange F))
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
    (vec : ZMod N → Z → (Fin 2 → A₁) → (Fin 2 → A₁) → Idx → F)
    (tor : ZMod N → Z → (Fin 2 → A₁) → (Fin 2 → A₁) → ∀ i, Labels WindowLabels i → F)
    {q D₀ : ℕ} 
    {pole : ℕ} (hpole : Fintype.card Blk*pole*q ≤ N^2)
    (hq : Fintype.card Blk*(1+15*(∑ i, Fintype.card (WindowLabels i))+D₀)*q ≤ N^2)
    (marked : InfinitePlace F → I → A₁ → Prop)
    (moving : InfinitePlace F → Fin 2 → A₁ → Prop)
    (fixedArch : InfinitePlace F → Fin 2 → A₁ → Prop)
    (hm : ∀ w i (x : A₁) (e : (Fin 2 → ZMod N) ≃ ZMod N × ZMod N),
      ∃ bad : Finset (Fin 2 → ZMod N), bad.card ≤ pole ∧ ∀ a ∉ bad, marked w i (x + (β₁.symm (e a)).val))
    (hmove : ∀ w j (x : A₁) (e : (Fin 2 → ZMod N) ≃ ZMod N × ZMod N),
      ∃ bad : Finset (Fin 2 → ZMod N), bad.card ≤ pole ∧ ∀ a ∉ bad, moving w j (x + (β₁.symm (e a)).val))
    (hf : ∀ w j (x : A₁) (e : (Fin 2 → ZMod N) ≃ ZMod N × ZMod N),
      ∃ bad : Finset (Fin 2 → ZMod N), bad.card ≤ pole ∧ ∀ a ∉ bad, fixedArch w j (x + (β₁.symm (e a)).val))
    (archRaw : ∀ (w : InfinitePlace F) (r : ZMod N) z (a : Fin 2 → A₁) (b : Fin 2 → A₁),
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
    let ok := manyNodeDoubleRows P₀ Q hQ basis β₁ β₁ idx
      (manyNodeDoubleGood (fun z i => base i z) mark)
    let a := manyNodeDoubleRows P₀ Q hQ basis β₁ β₁ idx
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
    let separated := manyNodeDoubleRows P₀ Q hQ basis β₁ β₁ idx
      (manyNodeDoubleSeparated (markedShort (g₂ false) (g₃ false)) (markedShort (g₂ true) (g₃ true))
        (fun z i => base i z) mark φ₀ φ₁ vec tor)
    (∃ b : FinitePlace F → ℝ, (∀ v, 0 ≤ b v) ∧
      (∀ st, coefficientCost st b (fun _ => 0) ≤ Caway*(1+Real.log N)) ∧
      ∃ bad : FinitePlace F → CurveBoxBlock I → ZMod N → Finset (Fin 2 → ZMod N),
        (∀ v r, ∑ i, (bad v i r).card ≤ awayCount) ∧
        ∀ v ∉ recv, ∀ y, curveBoxChartKeep idx (bad v) y → ∀ i,
          v (separated y i) ≤ Real.exp (b v)) →
    ∀ {n m : ℕ} [NeZero m] {V : Type} (e : Fin n ≃ SingleCol I (PairIndex I))
      (t₀ : Fin (N^2) ↪ ZMod N × ZMod N) (raw : (Fin d → ZMod N) → V → F),
    (∀ y, ok y → ∀ j, ∃ k, ratio (point (ok y) (a y)) k = raw y j) →
    ∀ c : ℕ, 0 < q → c ≤ m^2 → 1 ≤ c → 3 * (m^2*m^2) < N^2 →
    3 * ((((receivingPlaces F place).card + Fintype.card (InfinitePlace F)) *
      Fintype.card (Fin n → ZMod N)) * (m^2).choose c) < q^c → awayCount ≤ c →
    let lift := fun x : Fin n → ZMod N => x ∘ e.symm ∘ collapseCol ∘ idx
    let sample := univ.map (rank61SingleSample e t₀)
    let pt := fun y => if ok (lift y) then raw (lift y) else 0
    ∃ b : FinitePlace F → ℝ, (∀ v, 0 ≤ b v) ∧
      (∀ st, coefficientCost st b (fun _ => 0) ≤ Caway*(1+Real.log N)) ∧
    ∃ (S : Finset (Fin n → ZMod N)) (bad : FinitePlace F → Finset (Fin n → ZMod N)) (bad' : InfinitePlace F → Finset (Fin n → ZMod N)) (D₀ : (Fin n → ZMod N) → Ideal (𝓞 F)) (L₀ : Ideal (𝓞 F)),
      S ⊆ sample ∧ S.card = m^2 ∧ (∀ v (x : Fin n → ZMod N), (S.filter fun y => x+y ∈ bad v).card ≤ c) ∧
      (∀ v (x : Fin n → ZMod N), (S.filter fun y => x+y ∈ bad' v).card ≤ c) ∧
      (∀ x : Fin n → ZMod N, ∀ v,
        let rows := S.filter fun y =>
          let dec := curveModelDecode N P₀ Q hQ basis β₁ β₁ ((x+y) ∘ e.symm ∘ collapseCol)
          manyNodeDoubleGood (fun z i => base i z) mark (x (e.symm (.inl ())))
            (curveModelMarked N P₀ dec.1) (fun j => (dec.2.1 j).val)
            (fun j => (dec.2.2 j).val) ∧ x+y ∉ bad v
        let loss := Fintype.card I + 2 + 2 * ∑ i, Fintype.card (WindowLabels i) + c
        m^2 ≤ rows.card + loss ∧ (loss < m^2 → 0 < (rows.card : ℝ))) ∧
      (∀ x : Fin n → ZMod N, ∀ v,
        let rows := S.filter fun y =>
          let dec := curveModelDecode N P₀ Q hQ basis β₁ β₁ ((x+y) ∘ e.symm ∘ collapseCol)
          manyNodeDoubleGood (fun z i => base i z) mark (x (e.symm (.inl ())))
            (curveModelMarked N P₀ dec.1) (fun j => (dec.2.1 j).val)
            (fun j => (dec.2.2 j).val) ∧ x+y ∉ bad' v
        let loss := Fintype.card I + 2 + 2 * ∑ i, Fintype.card (WindowLabels i) + c
        m^2 ≤ rows.card + loss ∧ (loss < m^2 → 0 < (rows.card : ℝ))) ∧
      (∀ (v : ↥recv) y, y ∉ bad v.val → ∀ j,
        ‖algebraMap F (receiveField F p place ((receivingIndex F place).symm v)) (pt y j)‖ ≤ Real.exp cost) ∧
      (∀ v ∉ recv, ∀ y, y ∉ bad v → ∀ j, v (pt y j) ≤ Real.exp (b v)) ∧
      (∀ (w : InfinitePlace F) y, y ∉ bad' w → ∀ j, ‖w.embedding (pt y j)‖ ≤ Real.exp (max C₁ C₀*(1+Real.log N))) ∧
      (∀ y, D₀ y ≠ ⊥) ∧ L₀ ≠ ⊥ ∧ (∀ y, normalizedLogNorm (D₀ y) ≤ Crow*(1+Real.log N)) ∧
      normalizedLogNorm L₀ ≤ Caway*(1+Real.log N) ∧ (∀ y j, IdealClears (D₀ y) (pt y j)) ∧
      (∀ v ∉ recv, ∀ y, y ∉ bad v → emultiplicity v.maximalIdeal.asIdeal (D₀ y) ≤
        emultiplicity v.maximalIdeal.asIdeal L₀) ∧
      ∀ y, jointEnvelope (fun z => ∃ j, pt y j = z) (Crow*(1+Real.log N)) := by
  intro F K L Z A₁ _ _ _ _ _ _ _ _ _ _ _ _ N _ awayCount idx _ _ cop place _ _ σ hsσ
    P₀ Q hQ basis β₁ base proj g₂ g₃ M _ _ h1 h2 h3 h4 h6 a1 a2 a3 a4 a6 φ₀ φ₁ inj₀ inj₁
    mark u t hn hu ht hp fixed marksBound vec tor q D₀ pole hpole hq marked moving fixedArch
    hm hmove hf archRaw recv emb cost π ok a vector torus row separated outside
    n m _ V e t₀ raw sub c hq₀ hc₁ hc₂ hp₁ ht₁ hc₃ lift sample pt
  have source := rank61SingleActualIdeals p C B H C₁ C₀ Crow Caway hc hb
    (F:=F) (K:=K) (L:=L) (Z:=Z) (A₀:=A₁) (A₁:=A₁) (N:=N)
    awayCount idx cop place σ hsσ P₀ Q hQ basis β₁ β₁ base proj g₂ g₃ M
    h1 h2 h3 h4 h6 a1 a2 a3 a4 a6 φ₀ φ₁ inj₀ inj₁ mark u t hn hu ht hp
    fixed marksBound vec tor (q:=q) (D₀:=D₀) (pole:=pole) hpole hq marked moving
    fixedArch hm hmove hf archRaw vector torus row outside (m:=m) e t₀ raw sub c
    hq₀ hc₁ hc₂ hp₁ ht₁ hc₃
  obtain ⟨b, positive, price, S, bad, bad', D, L', incl, size, fin, arch, rest⟩ := source
  exact ⟨b, positive, price, S, bad, bad', D, L', incl, size, fin, arch,
    n7SampleOrbitDecodedBudget e P₀ Q hQ basis β₁ base proj mark t₀ S incl size bad fin,
    n7SampleOrbitDecodedBudget e P₀ Q hQ basis β₁ base proj mark t₀ S incl size bad' arch,
    rest⟩

#print axioms n7DecodedIdeals23
end Q484.JointCrystal
