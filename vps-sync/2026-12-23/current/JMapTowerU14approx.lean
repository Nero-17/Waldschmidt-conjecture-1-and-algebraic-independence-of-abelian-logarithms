import Q484.HeightFull.LatticeBasis
namespace Q484.Height

theorem u14_integral_projected_basis {p : ℕ} [Fact p.Prime] {I M : Type}
    [Fintype I] [DecidableEq I] [AddCommGroup M] [Module ℤ_[p] M]
    (f : M →ₗ[ℤ_[p]] (I → ℤ_[p])) (hf : Function.Injective f)
    (ha : ∃ a : ℕ, ∀ x : I → ℤ_[p], (p : ℤ_[p]) ^ a • x ∈ LinearMap.range f) :
    ∃ (e : Module.Basis I ℤ_[p] M) (J : Matrix I I ℤ), J.det ≠ 0 ∧
      (∀ i j, f (e j) i = (J i j : ℤ_[p])) ∧
      ∀ j (y : M), (∀ i, f y i = (J i j : ℤ_[p])) → y = e j := by
  obtain ⟨a,h⟩ := ha
  obtain ⟨e,J,he,hd⟩ := integral_lattice_basis f hf a h
  refine ⟨e,J,hd,he,?_⟩
  intro j y hy
  exact hf (funext fun i => (hy i).trans (he i j).symm)

theorem u14_full_lattice {p : ℕ} [Fact p.Prime] {I : Type}
    [Fintype I] [DecidableEq I] (L : Submodule ℤ_[p] (I → ℤ_[p]))
    (a : ℕ) (h : ∀ x : I → ℤ_[p], (p : ℤ_[p]) ^ a • x ∈ L) :
    ∃ (e : Module.Basis I ℤ_[p] L) (J : Matrix I I ℤ), J.det ≠ 0 ∧
      ∀ i j, (e j).val i = (J i j : ℤ_[p]) := by
  obtain ⟨e,J,hd,he,_⟩ := u14_integral_projected_basis L.subtype L.subtype_injective
    ⟨a,fun x => ⟨⟨_,h x⟩,rfl⟩⟩
  exact ⟨e,J,hd,he⟩

end Q484.Height
