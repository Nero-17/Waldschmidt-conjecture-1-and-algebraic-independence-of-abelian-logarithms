import JActualFourth18
namespace Q484.Native1421

theorem fifth19Orbit {R V I : Type*} [Field R] [AddCommGroup V] [Module R V] [LE I]
    (B : V →ₗ[R] V →ₗ[R] R) (ε : R) (n : ℤ) (x S : R)
    (hn : (n : R) ≠ 0) (hx : x ≠ 0) (v w : I → V) (Z W : Upper18 I → R) :
    ∃ (u : I → V) (c : Upper18 I → R),
      act18 B ε n u c (x,v,Z,S) = (x,w,W,S) := by
  let u := fun i => ((n : R) * x)⁻¹ • (w i - v i)
  let c := fun ij : Upper18 I =>
    (W ij - Z ij - ε * B (v ij.val.1) (u ij.val.2)) / x
  refine ⟨u,c,?_⟩
  unfold act18
  refine Prod.ext rfl (Prod.ext ?_ (Prod.ext ?_ rfl))
  · funext i
    change v i + ((n : R) * x) • (((n : R) * x)⁻¹ • (w i - v i)) = w i
    rw [smul_inv_smul₀ (mul_ne_zero hn hx), add_comm, sub_add_cancel]
  · funext ij
    dsimp only [c]
    rw [mul_div_cancel₀ _ hx]
    ring

theorem fifth18RealizedOrbit {R V I G : Type*} [Field R] [AddCommGroup V] [Module R V] [LE I]
    (B : V →ₗ[R] V →ₗ[R] R) (ε : R) (n : ℤ) (x S : R)
    (hn : (n : R) ≠ 0) (hx : x ≠ 0) (v w : I → V) (Z W : Upper18 I → R)
    (action : G → State18 R V I → State18 R V I) (fixed : G → Prop)
    (h : ∀ u c, ∃ g : G, fixed g ∧ ∀ z, action g z = act18 B ε n u c z) :
    ∃ g : G, fixed g ∧ action g (x,v,Z,S) = (x,w,W,S) := by
  obtain ⟨u,c,he⟩ := fifth19Orbit B ε n x S hn hx v w Z W
  obtain ⟨g,hg,ha⟩ := h u c
  exact ⟨g,hg,(ha _).trans he⟩
end Q484.Native1421
