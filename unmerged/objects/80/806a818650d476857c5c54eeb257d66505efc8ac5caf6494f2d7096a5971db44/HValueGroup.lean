import Q484.HeightFull.HValueModelLaw
import Q484.HeightFull.HJetComplexLaw
import Q484.HeightFull.ShortForm

namespace Q484.Height
open Q484.HeightGrid Q484.HeightDisk Filter Topology PowerSeries
set_option maxHeartbeats 2000000
variable (Λ : PeriodPair)
    {S A ζ : ℂ → ℂ} (d : SlopeDisc S A Λ.weierstrassP Λ.derivWeierstrassP ζ ⊤)
    (simple : ∀ w, S w = 0 → deriv S w ≠ 0)
    (zero : ∀ w ∈ Λ.lattice, S w = 0)
    (dz : ∀ w, S w ≠ 0 → HasDerivAt ζ (-Λ.weierstrassP w) w)
    {K I : Type} [NormedField K] [CharZero K] (f : K →+* ℂ)
    (F : PowerSeries K)
    (hf : ShortSeries (PowerSeries.map f F) (fun q => q^2 * Λ.weierstrassP q))
    (x y b : I → K) (g₂ : K) (hg : f g₂ = Λ.g₂)
    (z t : I → ℂ) (hs : ∀ i, S (z i) ≠ 0)
    (hx : ∀ i, f (x i) = Λ.weierstrassP (z i))
    (hy : ∀ i, f (y i) = Λ.derivWeierstrassP (z i))
    (hb : ∀ i, f (b i) = t i - ζ (z i))
include d simple zero dz hf hg hs hx hy hb

variable {L : Type} [NormedField L] [CharZero L] (g : K →+* L)
    (V : I → L) (s xq yq : L) (p : ℕ)
    (law : ReceiveLaw f g (fun i => initialH F (x i) (y i) (b i) g₂)
      (sSeries F) F (C (-2) * ySeries F) V s xq yq p)
include law

theorem receive_add (i j k : I) (hz : z k = z i + z j) (ht : t k = t i + t j)
    (bound : ‖g (x k)‖ ≤ (p:ℝ)^2) :
    let m := g (b i) + g (b j) - g (b k) + (g (y k)-yq)/(2*(g (x k)-xq))
    g (x k) ≠ xq ∧ s ≠ 0 ∧ m ≠ 0 ∧ V k = V i * V j / (-s * m) := by
  intro m
  have sk := hs k
  rw [hz] at sk
  have hl : f (b i + b j - b k) = coverSlope Λ.weierstrassP Λ.derivWeierstrassP (z i) (z j) := by
    rw [map_sub,map_add,hb,hb,hb,hz,ht,coverSlope_eq d simple _ _ (hs i) (hs j) sk]
    ring
  obtain ⟨hne,he⟩ := law.2.1 i j k (x k) (y k) _ bound
    (initialH_chord Λ d simple zero dz f F hf x y b g₂ hg z t hs hx hy hb i j k hz ht _ hl)
  rw [map_sub,map_add] at he
  have hv (l : I) : V l ≠ 0 := norm_ne_zero_iff.mp (by rw [law.1 l]; exact one_ne_zero)
  have hm : -s * m ≠ 0 := by
    intro h
    change V i * V j = -s * m * V k at he
    rw [h,zero_mul] at he
    exact mul_ne_zero (hv i) (hv j) he
  exact ⟨hne,neg_ne_zero.mp (left_ne_zero_of_mul hm),right_ne_zero_of_mul hm,
    (eq_div_iff hm).mpr ((mul_comm _ _).trans he.symm)⟩

theorem receive_neg (i j : I) (hz : z j = -z i) (ht : t j = -t i) :
    xq ≠ g (x i) ∧ s ≠ 0 ∧ V j = s^2 * (xq-g (x i)) / V i := by
  have he := law.2.2 i j (x i)
    (initialH_opposite Λ d simple zero dz f F hf x y b g₂ hg z t hs hx hy hb i j hz ht)
  have hv (l : I) : V l ≠ 0 := norm_ne_zero_iff.mp (by rw [law.1 l]; exact one_ne_zero)
  have hn := mul_ne_zero (hv i) (hv j)
  rw [he] at hn
  refine ⟨sub_ne_zero.mp (right_ne_zero_of_mul hn),?_,
    (eq_div_iff (hv i)).mpr ((mul_comm _ _).trans he)⟩
  intro h
  simp [h] at hn

#print axioms receive_add
#print axioms receive_neg
end Q484.Height
