import Mathlib

namespace Q484.Height
open Filter Topology Metric

/-- We only need the sum map at the origin. The inverse identity must
also hold at the sum, which may lie outside the smaller open set. -/
private theorem u13_sum_window {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    {K : Type*} [Add K] (l : G → K) (e : K → G)
    (left : ∀ᶠ x in 𝓝 (0 : G), e (l x) = x)
    (law : ∀ᶠ z : G × G in 𝓝 0, l (z.1 + z.2) = l z.1 + l z.2)
    (sum : ContinuousAt (fun z : G × G => z.1 + z.2) 0) :
    ∃ W ∈ 𝓝 (0 : G), ∀ x ∈ W, ∀ y ∈ W,
      l (x+y) = l x + l y ∧ e (l (x+y)) = x+y := by
  have tend : Tendsto (fun z : G × G => z.1 + z.2) (𝓝 0) (𝓝 0) := by
    simpa only [ContinuousAt, Prod.fst_zero, Prod.snd_zero, zero_add] using sum
  have both : {z : G × G | l (z.1 + z.2) = l z.1 + l z.2 ∧
      e (l (z.1 + z.2)) = z.1 + z.2} ∈ 𝓝 ((0 : G), (0 : G)) :=
    law.and (tend.eventually left)
  rw [nhds_prod_eq] at both
  obtain ⟨A,hA,B,hB,sub⟩ := Filter.mem_prod_iff.mp both
  exact ⟨A ∩ B,inter_mem hA hB,fun x hx y hy =>
    sub (show (x,y) ∈ A ×ˢ B from ⟨hx.1,hy.2⟩)⟩

theorem u13_local_ball_subgroup {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    (p : ℕ) [Fact p.Prime] (l : G → ℚ_[p]) (e : ℚ_[p] → G)
    (hl : l 0 = 0) (he : e 0 = 0)
    (tl : Tendsto l (𝓝 0) (𝓝 0)) (te : Tendsto e (𝓝 0) (𝓝 0))
    (left : ∀ᶠ x in 𝓝 0, e (l x) = x) (right : ∀ᶠ z in 𝓝 0, l (e z) = z)
    (law : ∀ᶠ z : G × G in 𝓝 0, l (z.1 + z.2) = l z.1 + l z.2)
    (sum : ContinuousAt (fun z : G × G => z.1 + z.2) 0)
    {E : Type*} [NormedAddCommGroup E] (T : G → E)
    (matchNorm : ∀ᶠ x in 𝓝 0, ‖l x‖ = ‖T x‖)
    (coord : ∀ᶠ x in 𝓝 0, ContinuousAt T x) :
    ∀ V ∈ 𝓝 (0 : G), ∃ H : AddSubgroup G, (H : Set G) ⊆ V ∧
      IsOpen (H : Set G) ∧ (H : Set G).Infinite ∧
      ∃ r : ℝ, 0 < r ∧ (H : Set G) = e '' ball 0 r ∧
        l '' (H : Set G) = ball 0 r ∧
        (∀ x ∈ H, ∀ y ∈ H, l (x+y) = l x + l y) ∧
        (∀ x ∈ H, e (l x) = x) ∧ (∀ z ∈ ball 0 r, l (e z) = z) := by
  intro V hV
  obtain ⟨W,hW,add⟩ := u13_sum_window l e left law sum
  have small : {x : G | x ∈ V ∧ x ∈ W ∧ e (l x) = x ∧
      ‖l x‖ = ‖T x‖ ∧ ContinuousAt T x} ∈ 𝓝 0 :=
    inter_mem hV (inter_mem hW (left.and (matchNorm.and coord)))
  obtain ⟨O,sub,op,hO⟩ := _root_.mem_nhds_iff.mp small
  have near : ∀ᶠ z in 𝓝 (0 : ℚ_[p]), e z ∈ O ∧ l (e z) = z :=
    (te.eventually (op.mem_nhds hO)).and right
  obtain ⟨r,hr,inside⟩ := Metric.mem_nhds_iff.mp near
  have ein (z : ℚ_[p]) (hz : z ∈ ball 0 r) : e z ∈ O := (inside hz).1
  have inv (z : ℚ_[p]) (hz : z ∈ ball 0 r) : l (e z) = z := (inside hz).2
  have eadd (z : ℚ_[p]) (hz : z ∈ ball 0 r) (w : ℚ_[p]) (hw : w ∈ ball 0 r) :
      e (z+w) = e z + e w := by
    obtain ⟨a,b⟩ := add (e z) (sub (ein z hz)).2.1 (e w) (sub (ein w hw)).2.1
    rw [a,inv z hz,inv w hw] at b
    exact b
  let H : AddSubgroup G := {
    carrier := e '' ball 0 r
    zero_mem' := ⟨0,mem_ball_self hr,he⟩
    add_mem' := by
      rintro _ _ ⟨z,hz,rfl⟩ ⟨w,hw,rfl⟩
      refine ⟨z+w,?_,eadd z hz w hw⟩
      rw [mem_ball,dist_zero_right] at hz hw ⊢
      exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max z w) (max_lt hz hw)
    neg_mem' := by
      rintro _ ⟨z,hz,rfl⟩
      have hn : -z ∈ ball (0 : ℚ_[p]) r := by
        simpa only [mem_ball,dist_zero_right,norm_neg] using hz
      refine ⟨-z,hn,?_⟩
      apply eq_neg_of_add_eq_zero_left
      rw [← eadd (-z) hn z hz,neg_add_cancel,he] }
  have hsub : (H : Set G) ⊆ O := by
    rintro _ ⟨z,hz,rfl⟩
    exact ein z hz
  have image : l '' (H : Set G) = ball 0 r := by
    ext z
    constructor
    · rintro ⟨_,⟨w,hw,rfl⟩,rfl⟩
      rwa [inv w hw]
    · intro hz
      exact ⟨e z,⟨z,hz,rfl⟩,inv z hz⟩
  have desc : (H : Set G) = O ∩ T ⁻¹' ball 0 r := by
    ext x
    constructor
    · intro hx
      have ho := hsub hx
      have hx' : l x ∈ ball 0 r := image ▸ Set.mem_image_of_mem l hx
      refine ⟨ho,?_⟩
      change T x ∈ ball 0 r
      simpa only [mem_ball,dist_zero_right,(sub ho).2.2.2.1] using hx'
    · rintro ⟨ho,ht⟩
      change T x ∈ ball 0 r at ht
      refine ⟨l x,?_,(sub ho).2.2.1⟩
      simpa only [mem_ball,dist_zero_right,(sub ho).2.2.2.1] using ht
  have opened : IsOpen (H : Set G) := by
    rw [desc]
    apply isOpen_iff_mem_nhds.mpr
    rintro x ⟨ho,ht⟩
    exact inter_mem (op.mem_nhds ho) ((sub ho).2.2.2.2.preimage_mem_nhds
      (isOpen_ball.mem_nhds ht))
  have inf : (H : Set G).Infinite := by
    intro fin
    have f := fin.image l
    rw [image] at f
    exact infinite_of_mem_nhds (0 : ℚ_[p]) (ball_mem_nhds _ hr) f
  exact ⟨H,fun _ hx => (sub (hsub hx)).1,opened,inf,r,hr,rfl,image,
    fun x hx y hy => (add x (sub (hsub hx)).2.1 y (sub (hsub hy)).2.1).1,
    fun _ hx => (sub (hsub hx)).2.2.1,inv⟩

#print axioms u13_local_ball_subgroup
end Q484.Height
