import Q484.JointCrystal.ManyNodeSampleReceive
import Q484.JointCrystal.ManyNodeReceiveCurve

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

theorem manyNodeReceiveRows {D : T → Type} [IsUltrametricDist L]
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
    ∃ accept : ↥recv → Grid → Prop,
      (∀ v y, (univ.filter fun z => ¬accept v (y + curveSampleEmbed idx z)).card * q ≤
        Fintype.card (Blk → Vec)) ∧
      (∀ v : FinitePlace F, 0 ≤ receivingCost p cost v) ∧
      (∀ s : Finset (FinitePlace F), coefficientCost s (receivingCost p cost) (fun _ => 0) ≤ cost) ∧
      ∀ (v : ↥recv) y, accept v y → ∀ j,
        v.val (ratio (point (ok y) (a y)) j) ≤ Real.exp (receivingCost p cost v.val) := by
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
  refine ⟨_,manyNodeSampleReceive idx p place σ hs ok a π bad (hb.trans hB) card hq ?_ ?_⟩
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
#print axioms manyNodeReceiveRows
end Q484.JointCrystal
