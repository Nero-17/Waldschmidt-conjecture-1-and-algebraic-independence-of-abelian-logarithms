import Q484.Crystal.ExceptionNeroGroundApply
import Q484.Crystal.ExceptionNeroPreimage

namespace Q484.Crystal

/-- Only values at the common rational tests need descend. The output
space itself consists of full functions and carries both kinds of action. -/
theorem exceptionNeroPreimageOrbit {L I H G R J γ : Type}
    [Field L] [Algebra L ℂ] [Fintype I] [Fintype J]
    (E : Type) [Field E] [NumberField E] [Algebra E ℂ]
    (ι : (I → L) →ₗ[L] (I → ℂ)) (hi : ∀ v i, ι v i = algebraMap L ℂ (v i))
    (q : H → G) (T : (I → ℂ) →ₗ[ℂ] (G → ℂ))
    (t : (I → L) →ₗ[L] (H → L))
    (ht : ∀ v h, T (ι v) (q h) = algebraMap L ℂ (t v h))
    (B : Submodule ℂ (G → ℂ)) (lift : B ≤ LinearMap.range T)
    (F : R → G → ℂ) (f : R → G → ℂ) (η : R → ℂ →ₗ[L] ℂ)
    (hf : ∀ r, f r ∈ B) (proj : ∀ r h, η r (f r (q h)) = F r (q h))
    (sep : ∀ r y, y ∈ LinearMap.range T → (∀ h, y (q h) = F r (q h)) → y = F r)
    (A : γ → (G → ℂ) → G → ℂ)
    (cover : LinearMap.range T ≤ Submodule.span ℂ (Set.range fun p : γ × R => A p.1 (F p.2)))
    (v : J → I → ℂ) (span : Submodule.span ℂ (Set.range v) = B.comap T)
    (read : (G → ℂ) →ₗ[ℂ] ℂ) (values : ∀ i, ∃ a : E, read (T (v i)) = algebraMap E ℂ a)
    (nz : ∃ i, read (T (v i)) ≠ 0) :
    ∃ c : J → ℂ, (∀ i, IsAlgebraic ℚ (c i)) ∧
      T (∑ i, c i • v i) ∈ B ∧ T (∑ i, c i • v i) ≠ 0 ∧
      ∀ W : Submodule ℂ (I → ℂ), exceptionNeroReadoutRows ι W →
        (∀ g y, y ∈ W.map T → A g y ∈ W.map T) →
        (∀ x, x ∉ W → ∃ r : (I → ℂ) →ₗ[ℂ] ℂ, W ≤ LinearMap.ker r ∧
          (∀ i, ∃ a : E, r (v i) = algebraMap E ℂ a) ∧ r x ≠ 0) →
        (∑ i, c i • v i) ∈ W → W = ⊤ := by
  let defined := fun S : Submodule ℂ (G → ℂ) =>
    S ≤ LinearMap.range T ∧ ∀ r : R, ∀ y ∈ S, ∃ z ∈ S, ∀ h, z (q h) = η r (y (q h))
  have gen : ∀ S : Submodule ℂ (G → ℂ), defined S → B ≤ S →
      (∀ g y, y ∈ S → A g y ∈ S) → LinearMap.range T ≤ S := by
    intro S hs sub stable
    refine cover.trans (Submodule.span_le.mpr ?_)
    rintro _ ⟨⟨g,r⟩,rfl⟩
    obtain ⟨z,hz,hq⟩ := hs.2 r (f r) (sub (hf r))
    have eq := sep r z (hs.1 hz) (fun h => (hq h).trans (proj r h))
    exact stable g (F r) (eq ▸ hz)
  obtain ⟨c,alg,mem,ne,finish⟩ := exceptionNeroPreimageGeneratorDefined E T B A
    lift defined gen v span read values nz
  refine ⟨c,alg,mem,ne,?_⟩
  intro W hw
  apply finish W
  constructor
  · rintro _ ⟨x,_,rfl⟩
    exact ⟨x,rfl⟩
  intro r y hy
  obtain ⟨x,hx,rfl⟩ := hy
  refine ⟨_,⟨_,exceptionNeroGroundApplyMem ι hi W hw (η r) x hx,rfl⟩,?_⟩
  intro h
  exact (exceptionNeroGroundApplyRow ι hi ((LinearMap.proj (q h)).comp T)
    ((LinearMap.proj h).comp t) (fun a => ht a h) (η r) x).symm

#print axioms exceptionNeroPreimageOrbit
end Q484.Crystal
