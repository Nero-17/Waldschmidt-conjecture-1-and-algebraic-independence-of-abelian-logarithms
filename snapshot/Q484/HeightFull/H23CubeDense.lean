import Q484.HeightFull.H23Cube
namespace Q484.Height
open Filter
theorem h23CubeDense {A T M : Type} [AddCommGroup A] [Infinite A]
    [AddCommGroup T] [AddCommGroup M] (i : M →+ T) (p : T →+ A)
    (ker : ∀ m, p (i m) = 0) (s : A → T) (sec : ∀ x, p (s x) = x)
    (μ : A → A → M)
    (assoc : ∀ x y z, μ x y + μ (x+y) z = μ y z + μ x (y+z))
    (X : Set A) (dense : ∀ᶠ x in cofinite, x ∈ X)
    (good : ∀ x ∈ X, ∀ᶠ y in cofinite, i (μ x y) = s x + s y - s (x+y)) :
    ∃ t : A → T, (∀ x, p (t x) = x) ∧ (∀ x ∈ X, t x = s x) ∧
      ∀ x y, i (μ x y) = t x + t y - t (x+y) := by
  have shift (x : A) : Tendsto (fun z : A => x + z) cofinite cofinite :=
    (show Function.Injective (fun z : A => x + z) from fun _ _ h => add_left_cancel h).tendsto_cofinite
  have fill (x : A) : ∃ a : T, p a = x ∧
      ∀ᶠ y in cofinite, i (μ x y) = a + s y - s (x+y) := by
    have back : Tendsto (fun z : A => x - z) cofinite cofinite :=
      (show Function.Injective (fun z : A => x - z) from fun _ _ h => sub_right_inj.mp h).tendsto_cofinite
    obtain ⟨u,hu,hv⟩ := (dense.and (back.eventually dense)).exists
    let v := x - u
    have h : u + v = x := by unfold v; abel
    refine ⟨s u + s v - i (μ u v), by rw [map_sub,map_add,sec,sec,ker,sub_zero,h], ?_⟩
    filter_upwards [good v hv, (shift v).eventually (good u hu)] with y hy hz
    have e := congrArg i (assoc u v y)
    rw [map_add,map_add,hy,hz,← add_assoc u v y,h] at e
    exact add_left_cancel (e.trans (by abel : _ = i (μ u v) +
      (s u + s v - i (μ u v) + s y - s (x+y))))
  choose t ht law using fill
  have same (x : A) (hx : x ∈ X) : t x = s x := by
    obtain ⟨y,hy,hz⟩ := ((law x).and (good x hx)).exists
    exact add_right_cancel (sub_left_inj.mp (hy.symm.trans hz))
  have all (x : A) : ∀ᶠ y in cofinite, i (μ x y) = t x + t y - t (x+y) := by
    filter_upwards [law x,dense,(shift x).eventually dense] with y hy hz hw
    rw [same y hz,same (x+y) hw,hy]
  refine ⟨t,ht,same,?_⟩
  intro x y
  obtain ⟨z,hz,hy,hx⟩ := ((all (x+y)).and ((all y).and ((shift y).eventually (all x)))).exists
  have e := congrArg i (assoc x y z)
  rw [map_add,map_add,hz,hy,hx,add_assoc x y z] at e
  exact add_right_cancel (e.trans (by abel : _ = (t x + t y - t (x+y)) +
    (t (x+y) + t z - t (x+(y+z)))))
#print axioms h23CubeDense
end Q484.Height
