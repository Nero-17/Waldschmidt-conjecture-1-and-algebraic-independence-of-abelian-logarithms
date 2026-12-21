import Q484.Geometry.Universal

namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry
open scoped CategoryTheory.MonObj
noncomputable section
variable {K : Type} [Field K] {A : AbelianVariety K}
    (E : VectorExtension A) (T : Over (Spec (.of K)))

def actualBostKernelEquiv (hd : E.degree = 1) :
    Γ(T.left,⊤) ≃+ (E.project T).ker := by
  let f : Γ(T.left,⊤) →+ (E.project T).ker :=
    { toFun := fun z => ⟨E.kernel T (fun _ => z), by
        rw [E.project_kernel T]
        exact ⟨_,rfl⟩⟩
      map_zero' := Subtype.ext (map_zero (E.kernel T))
      map_add' := fun z w => Subtype.ext (map_add (E.kernel T) (fun _ => z) (fun _ => w)) }
  apply AddEquiv.ofBijective f
  constructor
  · intro z w h
    have hh : E.kernel T (fun _ => z) = E.kernel T (fun _ => w) := congrArg Subtype.val h
    exact congrFun (E.faithful T hh) ⟨0,by omega⟩
  · intro x
    have hx : x.val ∈ (E.kernel T).range := (E.exactness T x.val).mp x.property
    obtain ⟨v,hv⟩ := hx
    let i : Fin E.degree := ⟨0,by omega⟩
    refine ⟨v i,Subtype.ext ?_⟩
    change E.kernel T (fun _ => v i) = x.val
    rw [← hv]
    apply congrArg (E.kernel T)
    funext j
    exact congrArg v (Fin.ext (by omega) : i = j)

#print axioms actualBostKernelEquiv
end
end Q484.HeightFull
