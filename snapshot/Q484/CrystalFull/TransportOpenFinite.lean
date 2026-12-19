import Q484.CrystalFull.TransportOpenFiniteReduce
namespace Q484.Crystal
open Filter
set_option maxHeartbeats 1200000

theorem transport_open_finite (O : Type*) [CommRing O] {M : Type*} [Field M] [Algebra O M]
    (x y : M) (hy : y ≠ 0) (a₁ a₂ a₃ a₄ a₆ : O)
    (hx3 : x ^ 3 = y ^ 2 + algebraMap O M a₁ * x * y + algebraMap O M a₃ * y -
      algebraMap O M a₂ * x ^ 2 - algebraMap O M a₄ * x - algebraMap O M a₆)
    (v e₀ : M) (hv : v ∈ Algebra.adjoin O ({x/y,y⁻¹} : Set M))
    (he₀ : e₀ ∈ Algebra.adjoin O ({x,y} : Set M)) :
    let R := Algebra.adjoin O ({x,y} : Set M)
    ∀ᶠ n : ℕ in atTop, ∀ e : R, (e : M) = y^n*(1+v*y⁻¹)+e₀ →
      Module.Finite O (R ⧸ Ideal.span {(⟨y,Algebra.subset_adjoin (by simp)⟩ : R) * e}) := by
  intro R
  let X : R := ⟨x,Algebra.subset_adjoin (by simp)⟩
  let Y : R := ⟨y,Algebra.subset_adjoin (by simp)⟩
  have hv' := openBound_clear O x y y (x/y) y⁻¹ (openBound_Y O x y)
    (by rw [mul_div_cancel₀ _ hy]
        simpa using openBound_monom O x y (i:=1) (j:=0) (n:=1) (by omega))
    (by rw [mul_inv_cancel₀ hy]; exact openBound_one O x y 1) v hv
  filter_upwards [hv',openBound_eventual O x y (y*e₀)
    (R.mul_mem Y.property he₀)] with n hn h₀
  intro e he
  let I : Ideal R := Ideal.span {Y*e}
  let q := Ideal.Quotient.mkₐ O I
  have hX : q X ^ 3 ∈ openBound O (q X) (q Y) 2 := by
    rw [← map_pow]
    apply openBound_map O X Y q
    apply openBound_lift O X Y R.val Subtype.val_injective
    rw [map_pow]
    exact openBound_cubic O x y a₁ a₂ a₃ a₄ a₆ hx3
  have hY : q Y ^ (n+1) ∈ openBound O (q X) (q Y) n := by
    have hzero : q (Y*e) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr
      (Ideal.subset_span (Set.mem_singleton _))
    have hl : Y^(n+1)-Y*e ∈ openBound O X Y n := by
      apply openBound_lift O X Y R.val Subtype.val_injective
      change y^(n+1)-y*(e:M) ∈ openBound O x y n
      rw [he,show y^(n+1)-y*(y^n*(1+v*y⁻¹)+e₀) = -(y^n*v+y*e₀) by
        rw [pow_succ]; field_simp; ring]
      exact Submodule.neg_mem _ (Submodule.add_mem _ hn h₀)
    simpa only [map_sub,map_pow,hzero,sub_zero] using openBound_map O X Y q hl
  have htop : openBound O (q X) (q Y) (n+2) = ⊤ := by
    apply top_unique
    intro b _
    obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective b
    obtain ⟨d,hd⟩ := (openBound_eventual O x y (a:M) a.property).exists
    exact openBound_reduce O (q X) (q Y) n hX hY d
      (openBound_map O X Y q (openBound_lift O X Y R.val Subtype.val_injective hd))
  exact ⟨htop ▸ openBound_fg O (q X) (q Y) (n+2)⟩

#print axioms transport_open_finite
end Q484.Crystal
