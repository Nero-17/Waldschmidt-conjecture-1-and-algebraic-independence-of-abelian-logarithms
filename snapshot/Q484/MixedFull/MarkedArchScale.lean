import Q484.PositiveSection.ZeroArch
import Q484.PositiveSection.LetterAbsorb

open CategoryTheory AlgebraicGeometry NumberField Finset
open scoped CategoryTheory.MonObj Classical Fin.CommRing
namespace Q484.Mixed
open Q484.Geometry Q484.Readout Q484.Division Q484.PositiveSection Q484.Scales Filter
set_option maxHeartbeats 2000000

theorem markedArchScale (k height : ℕ) :
    ∀ᶠ m : ℕ in atTop, ((m^k : ℕ) : ℝ)^height ≤ Real.exp (smoothR m ^ 2) := by
  filter_upwards [letterLogSmooth, eventually_ge_atTop 1,
    smooth_top.eventually (eventually_ge_atTop ((height : ℝ) * k))] with m hl hm hc
  have hm' : 1 ≤ (m : ℝ) := by exact_mod_cast hm
  have hR := smoothR_pos m
  rw [Nat.cast_pow, ← Real.log_le_iff_le_exp (by positivity), Real.log_pow, Real.log_pow,
    ← mul_assoc, sq]
  exact mul_le_mul hc hl (Real.log_nonneg hm') hR.le

variable {K F : Type} [Field K] [Field F] [Algebra K F] [NumberField F]
    {A : AbelianVariety K} {E : VectorExtension A} {n N : ℕ} [NeZero N]
    {base : fieldSource K ⟶ E.total} {J : Type} [Fintype J]
    (C : RegularChart E.total base J)
    (Q : fieldRows E.total F) (label : (Fin n → ZMod N) →+ fieldRows E.total F)

theorem markedArchFromGrid {q height : ℕ} {B : ℝ}
    (arch : InfinitePlace F → FullGrid (Fin n) N → Prop)
    (hw : ∀ w x, (univ.filter fun a : Option (Fin n) → Fin n → ZMod N =>
      ¬ arch w (x + gridTorsionEmbed (Fin n) N a)).card * q ≤
        Fintype.card (Option (Fin n) → Fin n → ZMod N))
    (hheight : ∀ w x, arch w x → rowHeight C Q label x w.embedding ≤ (N:ℝ)^height)
    (hB : (N:ℝ)^height ≤ Real.exp B) :
    ∃ ok : Bool × InfinitePlace F → FullGrid (Fin n) N → Prop,
      (∀ w x, (univ.filter fun a : Option (Fin n) → Fin n → ZMod N =>
        ¬ ok w (x + gridTorsionEmbed (Fin n) N a)).card * q ≤
          Fintype.card (Option (Fin n) → Fin n → ZMod N)) ∧
      (∀ v x, ok (false,v) x ↔ arch v x) ∧
      ∀ (v : InfinitePlace F) (b : Bool) z, ok (b,v) z →
        rowHeight C (if b then 0 else Q) label z v.embedding ≤ Real.exp B := by
  obtain ⟨other,hother,hh⟩ := zeroArch C Q label arch hw hheight
  refine ⟨fun w => if w.1 then other w.2 else arch w.2, ?_, fun _ _ => Iff.rfl, ?_⟩
  · rintro ⟨b,v⟩ x
    cases b
    · exact hw v x
    · exact hother v x
  · intro v b z hz
    cases b
    · exact (hheight v z hz).trans hB
    · exact (hh v z hz).trans hB

end Q484.Mixed
