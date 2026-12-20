import Q484.HeightFull.Rank61SingleReceive
import Q484.SingleCrystal.ChainReceiveCombined

namespace Q484.JointCrystal
open Q484.Local Q484.Division Q484.Crystal Q484.Height.MarkedProjection NumberField Finset IsDedekindDomain
open scoped Classical NumberField
set_option maxHeartbeats 2100000
set_option maxRecDepth 8192
variable {I J T F K L : Type} [Fintype I] [DecidableEq I] [Field F] [NumberField F]
    [Field K] [NumberField K] [Algebra K F] [NormedField L] [Algebra K L]
    {d N : ℕ} [NeZero N] (idx : Fin d ≃ Col I J)
local notation "Vec" => (Fin 2 → ZMod N)
local notation "Blk" => CurveBoxBlock I
local notation "Grid" => (Fin d → ZMod N)

open Q484.HeightGrid Q484.Height
private theorem rank61SingleReceiveRows {D : T → Type} [IsUltrametricDist L] {n m : ℕ}
    (e : Fin n ≃ SingleCol I J) (t₀ : Fin (m^2) ↪ ZMod N × ZMod N)
    (p : ℕ) [hp : Fact p.Prime] [NormedAlgebra ℚ_[p] L] (cop : ¬p ∣ N)
    (place : Ideal (𝓞 K)) [place.IsMaximal] [place.LiesOver (Ideal.span {(p : ℤ)})]
    (σ : ↥(primesOverFinset place (𝓞 F)) → (F →ₐ[K] L))
    (hs : ∀ t a, ‖σ t a‖ = ‖algebraMap F (receiveField F p place t) a‖)
    (ok : Grid → Prop) (a : Grid → Values (F:=F) D) (π : T ≃ Blk)
    {C D₀ q : ℕ} {R B H : ℝ} (hb : 0 ≤ B)
    (hq : Fintype.card Blk*(C+D₀)*q ≤ N^2)
    (hx : ∀ y, ok y → (a y).X = ((y (idx.symm .scalar)).val : F) / N) :
    let recv := receivingPlaces F place
    let emb := fun v : ↥recv => σ ((receivingIndex F place).symm v)
    let cost := max (max R (Real.log ((p:ℝ)^12))) (max B H)
    (∀ (v : ↥recv) i r, ∃ cut : Finset Vec, cut.card ≤ C ∧
      ∀ y, ok y → y (idx.symm .scalar) = r → curveBoxPair idx (π i) y ∉ cut →
      ‖emb v ((a y).W i)‖ ≤ (p:ℝ)^12 ∧ ‖emb v ((a y).W' i)‖ ≤ Real.exp R ∧
      ∀ j, ‖emb v (((a y).W i - (a y).U i j)⁻¹)‖ ≤ Real.exp R) →
    (∀ (bad : ↥recv → Blk → ZMod N → Finset Vec),
      (∀ v y, ok y → ∀ i, curveBoxPair idx (π i) y ∉ bad v (π i) (y (idx.symm .scalar)) →
        ‖emb v ((a y).W i)‖ ≤ (p:ℝ)^12) →
      ∀ v y, ok y → ∀ i, curveBoxPair idx (π i) y ∉ bad v (π i) (y (idx.symm .scalar)) →
        ‖emb v ((a y).B i)‖ ≤ Real.exp B) →
    (∃ bad : ↥recv → Blk → ZMod N → Finset Vec,
      (∀ v b r, (bad v b r).card ≤ D₀) ∧
      ∀ v y, ok y → ∀ i, curveBoxPair idx (π i) y ∉ bad v (π i) (y (idx.symm .scalar)) →
        ∀ j, ‖emb v ((a y).Y i j)‖ ≤ Real.exp H ∧ ‖emb v (((a y).Y i j)⁻¹)‖ ≤ Real.exp H) →
    (∀ v : FinitePlace F, 0 ≤ receivingCost p cost v) ∧
    (∀ s : Finset (FinitePlace F), coefficientCost s (receivingCost p cost) (fun _ => 0) ≤ cost) ∧
    ∀ (v : ↥recv) (x : Fin n → ZMod N),
      ((univ.map (rank61SingleSample e t₀)).filter fun y =>
        ¬ ∀ i, v.val ((fun z => ratio (point (ok z) (a z))) ((x+y) ∘ e.symm ∘ collapseCol ∘ idx) i) ≤
          Real.exp (receivingCost p cost v.val)).card ≤ Fintype.card Blk*(C+D₀) := by
  intro recv emb cost curve vector tor
  choose cut bound read using curve
  obtain ⟨window,hw,tw⟩ := tor
  let bad := fun v b r => cut v (π.symm b) r ∪ window v b r
  have card (v b r) : (bad v b r).card ≤ C+D₀ :=
    (card_union_le _ _).trans (Nat.add_le_add (bound _ _ _) (hw _ _ _))
  have cv (v : ↥recv) (y : Grid) (hy : ok y) (i : T)
      (h : curveBoxPair idx (π i) y ∉ bad v (π i) (y (idx.symm .scalar))) :=
    read v i _ y hy rfl (fun hm => h (mem_union_left _ (by simpa only [π.symm_apply_apply] using hm)))
  have vec := vector bad (fun v y hy i hi => (cv v y hy i hi).1)
  have hB : B ≤ cost := (le_max_left B H).trans (le_max_right _ _)
  have hH : H ≤ cost := (le_max_right B H).trans (le_max_right _ _)
  have hR : R ≤ cost := (le_max_left R _).trans (le_max_left _ _)
  have hP : (p:ℝ)^12 ≤ Real.exp cost := by
    have hh : Real.log ((p:ℝ)^12) ≤ cost := (le_max_right R _).trans (le_max_left _ _)
    exact (Real.log_le_iff_le_exp (by exact_mod_cast pow_pos hp.out.pos 12)).mp hh
  refine rank61SingleReceive idx e t₀ p place σ hs ok a π bad (hb.trans hB) card hq ?_ ?_
  · intro v y hy
    have hn : ‖(N:L)‖ = 1 := by
      rw [← map_natCast (algebraMap ℚ_[p] L) N,norm_algebraMap']
      exact Padic.norm_natCast_eq_one_iff.mpr (hp.out.coprime_iff_not_dvd.mpr cop)
    rw [hx y hy,map_div₀,map_natCast,map_natCast,norm_div,hn,div_one]
    exact (IsUltrametricDist.norm_natCast_le_one L _).trans (Real.one_le_exp (hb.trans hB))
  · intro v y hy i hi
    obtain ⟨hx',hy',hinv⟩ := cv v y hy i hi
    refine ⟨(vec v y hy i hi).trans (Real.exp_le_exp.mpr hB),hx'.trans hP,
      hy'.trans (Real.exp_le_exp.mpr hR),?_⟩
    intro j
    obtain ⟨ht,ht'⟩ := tw v y hy i (fun h => hi (mem_union_right _ h)) j
    exact ⟨(hinv j).trans (Real.exp_le_exp.mpr hR),ht.trans (Real.exp_le_exp.mpr hH),
      ht'.trans (Real.exp_le_exp.mpr hH)⟩
end Q484.JointCrystal

namespace Q484.JointCrystal
open Q484.Height Q484.HeightFull Q484.Crystal Q484.Height.MarkedProjection
open Q484.Local Q484.Division WeierstrassCurve.Affine NumberField Finset IsDedekindDomain
open scoped Classical NumberField
set_option maxHeartbeats 4200000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
variable {I F K L Z A₀ A₁ : Type} [LinearOrder I] [Fintype I] [Field F] [NumberField F]
    [Field K] [NumberField K] [Algebra K F] [NontriviallyNormedField L] [CharZero L]
    [Algebra K L] [IsUltrametricDist L] [CompleteSpace L]
    [AddCommGroup Z] [AddCommGroup A₀] [AddCommGroup A₁]
    {d N : ℕ} [NeZero N] {J : I → Type} [∀ i, Fintype (J i)]
local notation "Vec" => (Fin 2 → ZMod N)
local notation "Blk" => CurveBoxBlock I
local notation "Grid" => (Fin d → ZMod N)
local notation "Idx" => I ⊕ (Bool × Fin 2)

open Q484.HeightGrid
theorem rank61SingleReceiveActual {n m : ℕ} (idx : Fin d ≃ Col I (PairIndex I))
    (e : Fin n ≃ SingleCol I (PairIndex I)) (t₀ : Fin (m^2) ↪ ZMod N × ZMod N)
    (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] L] (cop : ¬p ∣ N)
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
    (mark : ∀ i, J i → A₁)
    (u t : ∀ i, J i → K) (hn : ∀ i j, (2:ℕ) • φ₁ (mark i j) ≠ 0)
    (hu : ∀ i j, markedX (φ₁ (mark i j)) = algebraMap K F (u i j))
    (ht : ∀ i j, markedY (φ₁ (mark i j)) = algebraMap K F (t i j))
    (C : ℝ) (hc : 0 ≤ C) (hp : (p:ℝ)^12 ≤ Real.exp C)
    (fixed : ∀ i v j, ‖σ v (algebraMap K F (curveCoefficient (K:=fun _ : Unit => Empty)
      (fun _ => g₂ i) (fun _ => g₃ i) (fun _ j => j.elim) (fun _ j => j.elim) j))‖ ≤ Real.exp C)
    (marksBound : ∀ i v j, ‖σ v (algebraMap K F (curveCoefficient (K:=fun _ : Unit => J i)
      (fun _ => g₂ true) (fun _ => g₃ true) (fun _ => u i) (fun _ => t i) j))‖ ≤ Real.exp C)
    (vec : ZMod N → Z → (Fin 2 → A₀) → (Fin 2 → A₁) → Idx → F)
    (tor : ZMod N → Z → (Fin 2 → A₀) → (Fin 2 → A₁) → ∀ i, Labels J i → F)
    {q D₀ : ℕ} {B H : ℝ} (hb : 0 ≤ B)
    (hq : Fintype.card Blk*(1+15*(∑ i, Fintype.card (J i))+D₀)*q ≤ N^2) :
    let recv := receivingPlaces F place
    let emb := fun v : ↥recv => σ ((receivingIndex F place).symm v)
    let cost := max (max (4*C) (Real.log ((p:ℝ)^12))) (max B H)
    let π := manyNodeReceiveBlock I
    let ok := manyNodeDoubleRows P₀ Q hQ basis β₀ β₁ idx
      (manyNodeDoubleGood (fun z i => base i z) mark)
    let a := manyNodeDoubleRows P₀ Q hQ basis β₀ β₁ idx
      (manyNodeDoublePhysical (markedShort (g₂ false) (g₃ false)) (markedShort (g₂ true) (g₃ true))
        (fun z i => base i z) mark φ₀ φ₁ vec tor)
    (∀ (bad : ↥recv → Blk → ZMod N → Finset Vec),
      (∀ v y, ok y → ∀ i, curveBoxPair idx (π i) y ∉ bad v (π i) (y (idx.symm .scalar)) →
        ‖emb v ((a y).W i)‖ ≤ (p:ℝ)^12) →
      ∀ v y, ok y → ∀ i, curveBoxPair idx (π i) y ∉ bad v (π i) (y (idx.symm .scalar)) →
        ‖emb v ((a y).B i)‖ ≤ Real.exp B) →
    (∃ bad : ↥recv → Blk → ZMod N → Finset Vec,
      (∀ v b r, (bad v b r).card ≤ D₀) ∧
      ∀ v y, ok y → ∀ i, curveBoxPair idx (π i) y ∉ bad v (π i) (y (idx.symm .scalar)) →
        ∀ j, ‖emb v ((a y).Y i j)‖ ≤ Real.exp H ∧ ‖emb v (((a y).Y i j)⁻¹)‖ ≤ Real.exp H) →
    (∀ v : FinitePlace F, 0 ≤ receivingCost p cost v) ∧
    (∀ s : Finset (FinitePlace F), coefficientCost s (receivingCost p cost) (fun _ => 0) ≤ cost) ∧
    ∀ (v : ↥recv) (x : Fin n → ZMod N),
      ((univ.map (rank61SingleSample e t₀)).filter fun y =>
        ¬ ∀ i, v.val ((fun z => ratio (point (ok z) (a z))) ((x+y) ∘ e.symm ∘ collapseCol ∘ idx) i) ≤
          Real.exp (receivingCost p cost v.val)).card ≤ Fintype.card Blk*(1+15*(∑ i, Fintype.card (J i))+D₀) := by
  intro recv emb cost π ok a vector units
  refine rank61SingleReceiveRows idx e t₀ p cop place σ hs ok a π (R:=4*C) hb hq
    (fun _ _ => rfl) ?_ vector units
  intro v i r
  let w := (receivingIndex F place).symm v
  let f := fun t => (σ t).toRingHom
  have pure₀ := manyNodePureSliceOfModel p (g₂ false) (g₃ false) f φ₀ inj₀ (M false)
    (h1 false) (h2 false) (h3 false) (h4 false) (h6 false)
    (a1 false) (a2 false) (a3 false) (a4 false) (a6 false) cop β₀ w C hc hp (fixed false w)
  have pure₁ := manyNodePureSliceOfModel p (g₂ true) (g₃ true) f φ₁ inj₁ (M true)
    (h1 true) (h2 true) (h3 true) (h4 true) (h6 true)
    (a1 true) (a2 true) (a3 true) (a4 true) (a6 true) cop β₁ w C hc hp (fixed true w)
  have marked (l : I) (s : ZMod N) := manyNodeCurveSliceOfModel p (g₂ true) (g₃ true) f φ₁ inj₁ (M true)
    (h1 true) (h2 true) (h3 true) (h4 true) (h6 true)
    (a1 true) (a2 true) (a3 true) (a4 true) (a6 true) cop β₁ w (s.val • base l Q)
    (Equiv.neg Vec) (mark l) (fun _ _ => 0) (u l) (t l) (hn l) (hu l) (ht l) C hc hp (marksBound l w)
  obtain ⟨cut,card,run⟩ := manyNodeReceiveDouble idx P₀ Q hQ basis β₀ β₁ base proj
    (markedShort (g₂ false) (g₃ false)) (markedShort (g₂ true) (g₃ true))
    mark φ₀ φ₁ vec tor (f w) p C pure₀ pure₁ marked i r
  exact ⟨cut,card,fun y _ => run y⟩

#print axioms rank61SingleReceiveActual
end Q484.JointCrystal

