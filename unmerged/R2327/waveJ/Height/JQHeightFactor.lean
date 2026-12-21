import JPHeightOverlap
open MvPolynomial
namespace Q484.Height.SegreChart
variable {I J : Type} (K : Type) [Field K] (a : I) (b : J)
  [DecidableEq I] [DecidableEq J]
theorem chart_specialize_ring {L : Type} [CommRing L] [Algebra K L]
    (w : I × J → L) (h : w (a,b) = 1)
    (hw : ∀ i j, w (i,j) = w (i,b) * w (a,j)) :
    ∃! f : MvPolynomial ({i : I // i ≠ a} ⊕ {j : J // j ≠ b}) K →ₐ[K] L,
      f.comp (chartMap K a b) =
        aeval (fun p : {p : I × J // p ≠ (a,b)} => w p.val) := by
  let f : MvPolynomial ({i : I // i ≠ a} ⊕ {j : J // j ≠ b}) K →ₐ[K] L :=
    aeval (Sum.elim (fun i => w (i.val,b)) (fun j => w (a,j.val)))
  have hf : f.comp (chartMap K a b) =
      aeval (fun p : {p : I × J // p ≠ (a,b)} => w p.val) := by
    ext p
    obtain ⟨⟨i,j⟩,hne⟩ := p
    by_cases hi : i = a
    · subst i
      have hj : j ≠ b := fun E => hne (by rw [E])
      simp [chartMap, f, hj]
    by_cases hj : j = b
    · subst j
      simp [chartMap, f, hi]
    simp [chartMap, f, hi, hj, (hw i j).symm]
  refine ⟨f,hf,?_⟩
  intro g hg
  apply DFunLike.ext
  intro u
  obtain ⟨v,rfl⟩ := chartMap_surjective K a b u
  exact DFunLike.congr_fun (hg.trans hf.symm) v
end Q484.Height.SegreChart

