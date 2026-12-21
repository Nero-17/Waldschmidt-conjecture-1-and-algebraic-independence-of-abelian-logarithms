import Mathlib

open CategoryTheory AlgebraicGeometry
namespace Q484.Crystal

/-- Over a local base, two sections with distinct special points are
disjoint whenever the second section has closed image. -/
theorem exception_sections_disjoint {R : Type} [CommRing R] [IsLocalRing R]
    {X : Scheme.{0}} (π : X ⟶ Spec (.of R)) (s t : Spec (.of R) ⟶ X)
    (hs : s ≫ π = 𝟙 _) (ht : t ≫ π = 𝟙 _) [IsClosedImmersion t]
    (hne : s (IsLocalRing.closedPoint R) ≠ t (IsLocalRing.closedPoint R)) :
    Disjoint (Set.range s) (Set.range t) := by
  let U : X.Opens := ⟨(Set.range t)ᶜ, t.isClosedEmbedding.isClosed_range.isOpen_compl⟩
  have hc : IsLocalRing.closedPoint R ∈ s ⁻¹ᵁ U := by
    change s (IsLocalRing.closedPoint R) ∉ Set.range t
    rintro ⟨x,hx⟩
    have eq : x = IsLocalRing.closedPoint R := by
      let c : Spec (.of R) := IsLocalRing.closedPoint R
      have left : (t ≫ π) x = x := by rw [ht]; rfl
      have right : (s ≫ π) c = c := by rw [hs]; rfl
      exact left.symm.trans ((congrArg π hx).trans right)
    exact hne (hx.symm.trans (congrArg t eq))
  have all : ⊤ ≤ s ⁻¹ᵁ U :=
    ((IsLocalRing.closedPoint_mem_iff (R := R) (s ⁻¹ᵁ U)).mp hc).ge
  apply Set.disjoint_left.mpr
  rintro _ ⟨x,rfl⟩
  exact all (show x ∈ (⊤ : (Spec (.of R)).Opens) from trivial)

/-- A lifted kernel identified with the special kernel by reduction
therefore gives disjoint sections of the good model. -/
theorem exception_kernel_sections {R : Type} [CommRing R] [IsLocalRing R]
    {X : Scheme.{0}} (π : X ⟶ Spec (.of R))
    {L H : Type} [AddCommGroup L] [AddCommGroup H] (f : L ≃+ H)
    (point : H → X) (inj : Function.Injective point)
    (s : L → (Spec (.of R) ⟶ X)) (sec : ∀ x, s x ≫ π = 𝟙 _)
    (closed : ∀ x, IsClosedImmersion (s x))
    (red : ∀ x, s x (IsLocalRing.closedPoint R) = point (f x)) :
    Pairwise (fun x y => Disjoint (Set.range (s x)) (Set.range (s y))) := by
  intro x y hxy
  let _ := closed y
  apply exception_sections_disjoint π (s x) (s y) (sec x) (sec y)
  rw [red, red]
  exact fun h => hxy (f.injective (inj h))

#print axioms exception_sections_disjoint
#print axioms exception_kernel_sections
end Q484.Crystal
