import Q484.Smooth.Ideal
import Q484.Upper.NodeLocal

namespace Q484.HeightGrid
open NumberField Q484.Smooth Q484.Upper

variable {F X S : Type} [Field F] [NumberField F] [Fintype X] [DecidableEq X]
  {D : Ideal (𝓞 F)} (raw : S → Matrix X X F)

theorem raw_word_clears (h : ∀ s i j, IdealClears D (raw s i j))
    (w : List S) (i j : X) :
    IdealClears (D ^ w.length) ((w.map raw).prod i j) := by
  induction w generalizing i with
  | nil =>
    rw [List.map_nil, List.prod_nil, Matrix.one_apply]
    intro a _
    split
    · exact ⟨a, mul_one _⟩
    · exact ⟨0, by simp⟩
  | cons s w ih =>
    rw [List.length_cons, pow_succ', List.map_cons, List.prod_cons, Matrix.mul_apply]
    exact IdealClears.sum fun k _ => (h s i k).mul (ih k)

theorem raw_grid_multiplier (h : ∀ s i j, IdealClears D (raw s i j))
    {d : 𝓞 F} (hd : d ∈ D) (m : Ideal (𝓞 F)) :
    (∀ s i j, algebraMap (𝓞 F) F d * raw s i j ∈ nodeRing F m) ∧
    ∀ (p : ℕ) (w : List S), w.length ≤ p → ∀ i j,
      algebraMap (𝓞 F) F d ^ p * (w.map raw).prod i j ∈ nodeRing F m := by
  constructor
  · intro s i j
    obtain ⟨b, hb⟩ := h s i j d hd
    rw [hb]
    exact nodeRing_mem F m b
  · intro p w hw i j
    have hp : d ^ p ∈ D ^ p := Ideal.pow_mem_pow hd p
    obtain ⟨b, hb⟩ := (raw_word_clears raw h w i j).restrict
      (Ideal.pow_le_pow_right hw) (d ^ p) hp
    rw [← map_pow, hb]
    exact nodeRing_mem F m b

#print axioms raw_word_clears
#print axioms raw_grid_multiplier
end Q484.HeightGrid
