import Mathlib
namespace Q484.Height
open Set TopologicalSpace

/-- The topology on tuples is the one induced by geometric points of
the finite-type power, not the product of the individual topologies.
Only translations and translated inversion are used. -/
theorem n18OrbitIdentity {K I X : Type*} [Field K] [DecidableEq K]
    (E : WeierstrassCurve K) [E.IsElliptic] [Fintype I]
    [TopologicalSpace X] [NoetherianSpace X]
    (point : (I → E.toAffine.Point) → X) (dense : DenseRange point)
    [TopologicalSpace (I → E.toAffine.Point)]
    (ind : Topology.IsInducing point)
    (left : ∀ x : I → E.toAffine.Point, Continuous (fun y => x - y))
    (right : ∀ y : I → E.toAffine.Point, Continuous (fun x => x - y))
    (P : I → E.toAffine.Point) (Z : Set X) (closed : IsClosed Z)
    (proper : Z ≠ univ) (orbit : ∀ n : ℤ, point (n • P) ∈ Z) :
    ∃ (C H : AddSubgroup (I → E.toAffine.Point)) (n : ℕ) (label : ℤ → Fin n),
      (C : Set (I → E.toAffine.Point)) = closure (range fun j : ℤ => j • P) ∧
      (H : Set (I → E.toAffine.Point)) = connectedComponentIn (C : Set _) 0 ∧
      H ≠ ⊤ ∧ ∀ j k, label j = label k → j • P - k • P ∈ H := by
  classical
  letI : NoetherianSpace (I → E.toAffine.Point) := ind.noetherianSpace
  let S := closure (range fun j : ℤ => j • P)
  have mem (j : ℤ) : j • P ∈ S := subset_closure ⟨j,rfl⟩
  have zero : (0 : I → E.toAffine.Point) ∈ S := by simpa using mem 0
  have sub : ∀ x ∈ S, ∀ y ∈ S, x - y ∈ S := by
    intro x hx y hy
    have h : S ⊆ (fun u => u - y) ⁻¹' S := by
      refine closure_minimal ?_ (isClosed_closure.preimage (right y))
      rintro _ ⟨j,rfl⟩
      have h' : S ⊆ (fun v => j • P - v) ⁻¹' S := by
        refine closure_minimal ?_ (isClosed_closure.preimage (left (j • P)))
        rintro _ ⟨k,rfl⟩
        exact subset_closure ⟨j-k,sub_smul j k P⟩
      exact h' hy
    exact h hx
  let C : AddSubgroup (I → E.toAffine.Point) :=
    { carrier := S
      zero_mem' := zero
      neg_mem' := fun {x} hx => by simpa using sub 0 zero x hx
      add_mem' := fun {x y} hx hy => by simpa using sub x hx (0-y) (sub 0 zero y hy) }
  have diff (x y : I → E.toAffine.Point) (hx : x ∈ S) (hy : y ∈ connectedComponentIn S x) :
      x - y ∈ connectedComponentIn S 0 := by
    have h := (left x).continuousOn.mapsTo_connectedComponentIn hx hy
    have hi : (fun v => x - v) '' S ⊆ S := by
      rintro _ ⟨v,hv,rfl⟩
      exact sub x hx v hv
    simpa only [sub_self] using connectedComponentIn_mono _ hi h
  let U := connectedComponentIn S (0 : I → E.toAffine.Point)
  have uz : (0 : I → E.toAffine.Point) ∈ U := mem_connectedComponentIn zero
  have us : ∀ x ∈ U, ∀ y ∈ U, x - y ∈ U := by
    intro x hx y hy
    apply diff x y (connectedComponentIn_subset S 0 hx)
    rw [← connectedComponentIn_eq hx]
    exact hy
  let H : AddSubgroup (I → E.toAffine.Point) :=
    { carrier := U
      zero_mem' := uz
      neg_mem' := fun {x} hx => by simpa using us 0 uz x hx
      add_mem' := fun {x y} hx hy => by simpa using us x hx (0-y) (us 0 uz y hy) }
  letI : Fintype (irreducibleComponents S) :=
    (NoetherianSpace.finite_irreducibleComponents (α := S)).fintype
  let L (j : ℤ) : S := ⟨j • P,mem j⟩
  let tag (j : ℤ) : irreducibleComponents S :=
    ⟨irreducibleComponent (L j),irreducibleComponent_mem_irreducibleComponents _⟩
  let enc := Fintype.equivFin (irreducibleComponents S)
  refine ⟨C,H,_,fun j => enc (tag j),rfl,rfl,?_,?_⟩
  · intro ht
    have hs : S ⊆ point ⁻¹' Z := by
      refine closure_minimal ?_ (closed.preimage ind.continuous)
      rintro _ ⟨j,rfl⟩
      exact orbit j
    apply proper
    apply eq_univ_of_forall
    intro z
    apply closure_minimal (s := range point) _ closed (dense z)
    rintro _ ⟨x,rfl⟩
    exact hs (connectedComponentIn_subset S 0 (show x ∈ H by rw [ht]; trivial))
  · intro j k h
    have eq : irreducibleComponent (L j) = irreducibleComponent (L k) :=
      congrArg Subtype.val (enc.injective h)
    have hk : L k ∈ irreducibleComponent (L j) := by rw [eq]; exact mem_irreducibleComponent
    have hconn : L k ∈ connectedComponent (L j) :=
      isIrreducible_irreducibleComponent.isConnected.subset_connectedComponent
        mem_irreducibleComponent hk
    apply diff _ _ (mem j)
    rw [connectedComponentIn_eq_image (mem j)]
    exact ⟨L k,hconn,rfl⟩

end Q484.Height
