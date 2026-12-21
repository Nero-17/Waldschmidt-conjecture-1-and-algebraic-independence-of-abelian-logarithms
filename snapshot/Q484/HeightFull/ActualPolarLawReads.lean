import Q484.HeightFull.ActualPolarLawOverlap

open CategoryTheory AlgebraicGeometry
namespace Q484.HeightFull.ActualVectorAtlas
set_option backward.isDefEq.respectTransparency false
variable {S T : Scheme.{0}} {U V : S.Opens} {R : Type} [Field R]
local notation "I₀" => (U ⊓ V : S.Opens)

theorem polarReadsInverse (r : (I₀).toScheme ⟶ V.toScheme)
    (hr : r ≫ V.ι = (I₀).ι)
    (d : Γ((I₀).toScheme,⊤)) (s : Γ(V.toScheme,⊤)) (hd : d * r.appTop s = 1)
    (φ : Γ(T,⊤) →+* R) (p : Input U V T) (t : R)
    (value : ∀ q : T ⟶ V.toScheme, q ≫ V.ι = foot U V p → φ (q.appTop s) = t) :
    ReadsShift d φ p t⁻¹ := by
  intro x hx
  have h := congrArg (fun a => φ (x.appTop a)) hd
  simp only [map_mul, map_one] at h
  have hs : φ (x.appTop (r.appTop s)) = t :=
    value (x ≫ r) (by rw [Category.assoc, hr, hx])
  rw [hs] at h
  exact eq_inv_of_mul_eq_one_left h

#print axioms polarReadsInverse
end Q484.HeightFull.ActualVectorAtlas
