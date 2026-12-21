import Mathlib
namespace Q484.PackSeven

theorem n7_graph_ideal_sum {K R L : Type*} [Fintype K] [CommRing R] [CommRing L]
    (d : K → R) (D : R) (hD : D ∈ Ideal.span (Set.range d)) :
    ∃ b : K → R, D = ∑ k, b k * d k ∧
      ∀ F : R →+* L, F D = ∑ k, F (b k) * F (d k) := by
  classical
  have hs : ∃ b : K → R, D = ∑ k, b k * d k := by
    induction hD using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨k,rfl⟩ := hx
      refine ⟨fun j => if j = k then 1 else 0,?_⟩
      simp [ite_mul]
    | zero => exact ⟨fun _ => 0,by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨a,ha⟩ := hx
      obtain ⟨b,hb⟩ := hy
      refine ⟨fun k => a k + b k,?_⟩
      simp only [add_mul,Finset.sum_add_distrib,ha,hb]
    | smul r x _ hx =>
      obtain ⟨a,ha⟩ := hx
      refine ⟨fun k => r * a k,?_⟩
      rw [smul_eq_mul,ha,Finset.mul_sum]
      exact Finset.sum_congr rfl (fun k _ => (mul_assoc r (a k) (d k)).symm)
  obtain ⟨b,hb⟩ := hs
  exact ⟨b,hb,fun F => by rw [hb,map_sum]; simp only [map_mul]⟩

end Q484.PackSeven
