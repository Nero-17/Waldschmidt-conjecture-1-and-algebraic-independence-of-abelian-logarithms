import Q484.Local.EnvelopeIdeal
import Q484.MovingCompare.GroupWindowBounds
import Q484.MovingCompare.WordSize

namespace Q484.JointCrystal
open Q484.Local Q484.MovingCompare Q484.Smooth
open scoped Classical

theorem curveShiftHeight {K X S : Type} [Field K] [NumberField K] [Fintype X] [DecidableEq X]
    {m u C len : ℕ} {R : ℝ} (hm : 1 ≤ m) (hr : 4 ≤ R) (hu : (u:ℝ) ≤ R)
    (hl : (len:ℝ) ≤ R) (hd : Fintype.card X ≤ 2^u)
    (Z : S → Matrix X X K)
    (env : jointEnvelope (fun z => ∃ t i j, Z t i j = z) ((m:ℝ)*R^(C+101)*Real.log 2))
    (arch : ∀ (ψ : K →+* ℂ) t i j, ‖ψ (Z t i j)‖ ≤ (2:ℝ)^((m:ℝ)*R^(C+101)))
    {n l : ℕ} (x : ℝ) (digits : Fin (n*l) × Bool → ℤ → List S)
    (hlen : ∀ t y, (digits t y).length ≤ len) :
    let w := (m:ℝ)*R^((C+130:ℕ):ℝ)
    Nonempty (WordSize (n := n) (l := l) x Z digits w ((2:ℝ)^w)) := by
  have hr₀ : 0 ≤ R := by linarith
  have hp : 0 ≤ (m:ℝ)*R^(C+101) := by positivity
  obtain ⟨J,hJ,hcost,hden⟩ := env.ideal
  obtain ⟨_,_,hb,hlog⟩ := group_window_bounds 0 0 u (Fintype.card X) len 0 m C
    ((m:ℝ)*R^(C+101)) ((m:ℝ)*R^(C+101)) R hm hr
    (by simp; positivity) (by simpa using hr₀) hu hl hd hp le_rfl (by simpa using hp) le_rfl
  intro w
  unfold w
  rw [Real.rpow_natCast]
  refine ⟨⟨J,hJ,len,(2:ℝ)^((m:ℝ)*R^(C+101)),by positivity,fun a j _ => hlen a j,
    fun _ _ _ z _ i j => hden _ ⟨z,i,j,rfl⟩, fun _ _ _ z _ ψ i j => arch ψ z i j,?_,?_⟩⟩
  · simpa using hb
  · simp at hlog
    exact le_trans (mul_le_mul_of_nonneg_left
      (hcost.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
        (Real.log_nonneg (by norm_num)))) (Nat.cast_nonneg len)) hlog

theorem curveShiftDimension {A B J G T : Type} [Fintype A] [Fintype B] [Fintype J]
    [Fintype G] [Fintype T] [DecidableEq T] [Nonempty T]
    (h : 0 < Fintype.card (A × ((B × (T → G)) × (T → J)))) :
    Fintype.card (J × G) ≤ Fintype.card (A × ((B × (T → G)) × (T → J))) := by
  obtain ⟨a,⟨b,_⟩,_⟩ := Fintype.card_pos_iff.mp h
  obtain ⟨t⟩ := ‹Nonempty T›
  exact Fintype.card_le_of_injective (fun p : J × G => (a,(b,fun _ : T => p.2),fun _ : T => p.1))
    (Function.LeftInverse.injective (g := fun x => (x.2.2 t,x.2.1.2 t)) (fun _ => rfl))

end Q484.JointCrystal

