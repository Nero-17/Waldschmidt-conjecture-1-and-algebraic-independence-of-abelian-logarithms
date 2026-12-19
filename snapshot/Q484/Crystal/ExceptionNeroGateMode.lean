import Q484.Crystal.ExceptionNeroGatePhysicalAt
import Q484.Crystal.ExceptionNeroModeLegal

namespace Q484.Crystal
open scoped Classical
variable {L D I H J : Type} [Field L] [Algebra L ℂ] [Fintype H]
set_option maxHeartbeats 1000000

noncomputable def neroGateModeColumns [Fintype D] [DecidableEq D] {N : ℕ} {m : D → ℕ}
    (e : (Σ a, Fin (m a)) ≃ Fin N) (p q : Fin 4 → L × L)
    (tag : ∀ a, Fin (m a) → Fin 4) (port : D → I)
    (G : H → I → Matrix (Fin 2) (Fin 2) L) (F : J → H → L) :=
  Submodule.span ℂ {f : H → ℂ | ∃ v : (∀ a, NeroBalanced (m a)) → L,
    (∀ r, neroModeTest e p q tag port G r v ∈ Submodule.span L (Set.range F)) ∧
    ∃ r, f = fun h => algebraMap L ℂ (neroModeTest e p q tag port G r v h)}

theorem exceptionNeroGateModeColumns [Fintype D] [DecidableEq D] {N : ℕ} {m : D → ℕ}
    (e : (Σ a, Fin (m a)) ≃ Fin N) (p q : Fin 4 → L × L)
    (tag : ∀ a, Fin (m a) → Fin 4) (port : D → I)
    (G : H → I → Matrix (Fin 2) (Fin 2) L) (g : H → I → NeroSL ℂ)
    (hg : ∀ h i j k, (g h i).val j k = algebraMap L ℂ (G h i j k))
    (F : J → H → L) (row : ((Fin N → Fin 2) → ℂ) →ₗ[ℂ] ℂ)
    (hm : row ∈ Submodule.span ℂ (Set.range (fun u : ∀ a, NeroBalanced (m a) =>
      neroBlockRow e (fun a => neroModeAtom (neroModeCast p) (neroModeCast q) (tag a) (u a)))))
    (safe : ∀ r : Fin N → Fin 2, (fun h => row (neroGridAction (fun j => port (e.symm j).1)
      (g h) (Pi.single r 1))) ∈ Submodule.span ℂ (Set.range fun z h => algebraMap L ℂ (F z h)))
    (x : (Fin N → Fin 2) → ℂ) :
    (fun h => row (neroGridAction (fun j => port (e.symm j).1) (g h) x)) ∈
      neroGateModeColumns e p q tag port G F := by
  let T := neroGateModeColumns e p q tag port G F
  let A := fun h => neroGridAction (fun j => port (e.symm j).1) (g h)
  let E : ((Fin N → Fin 2) → ℂ) →ₗ[ℂ] (H → ℂ) := LinearMap.pi fun h => row.comp (A h)
  change E x ∈ T
  have decomp : x = ∑ r, x r • Pi.single r (1 : ℂ) := by
    funext j
    simp [Finset.sum_apply, Pi.single_apply]
  rw [decomp,map_sum]
  apply Submodule.sum_mem
  intro r _
  rw [map_smul]
  apply Submodule.smul_mem
  let B : (((Fin N → Fin 2) → ℂ) →ₗ[ℂ] ℂ) →ₗ[ℂ] (H → ℂ) :=
    LinearMap.pi fun h => LinearMap.applyₗ (R:=ℂ) (A h (Pi.single r 1))
  change row ∈ T.comap B
  refine (Submodule.span_le.mpr ?_) (exceptionNeroModeLegal e p q tag port G g hg F row hm safe)
  rintro _ ⟨v,hv,rfl⟩
  apply Submodule.subset_span (R:=ℂ) (s:={f : H → ℂ | ∃ v : (∀ a, NeroBalanced (m a)) → L,
    (∀ r, neroModeTest e p q tag port G r v ∈ Submodule.span L (Set.range F)) ∧
    ∃ r, f = fun h => algebraMap L ℂ (neroModeTest e p q tag port G r v h)})
  exact ⟨v,hv,r,funext (exceptionNeroModeModel e p q tag port G g hg r v)⟩

variable {Ω : Type} [Fintype I] [DecidableEq I] [Fintype Ω]

theorem exceptionNeroGateMode (w : ℂ) (hw : w^2 = -3)
    (ℓ : Ω → I → (Fin 2 → ℂ) →ₗ[ℂ] ℂ) (c : Ω → ℂ)
    (d : I → ℕ) (t k : Ω → I → ℕ)
    (ht : ∀ ω i, t ω i ≤ d i) (et : ∀ ω i, Even (t ω i)) (hk : ∀ ω i, k ω i ≤ t ω i)
    (R U : Fin 4 → Fin 5 → ℂ)
    (hrows : neroJointRows ℓ c (fun i => 4*d i) (fun i => 3*d i) t k w R U ⊆
      neroGateSpan (fun i => 3*d i) (neroPolarFunction t k ℓ c))
    (p q : Fin 4 → L × L)
    (hp : neroModeCast p = neroConcreteNormalize (neroConcreteP w))
    (hq : neroModeCast q = neroConcreteNormalize (neroConcreteQ w))
    (G : H → I → Matrix (Fin 2) (Fin 2) L) (g : H → I → NeroSL ℂ)
    (hg : ∀ h i j k, (g h i).val j k = algebraMap L ℂ (G h i j k))
    (F : J → H → L)
    (hs : ∀ f ∈ neroGateSpan (fun i => 3*d i) (neroPolarFunction t k ℓ c),
      (fun h => f (g h)) ∈ Submodule.span ℂ (Set.range fun z h => algebraMap L ℂ (F z h)))
    (Z : (I → NeroSL ℂ) → ℂ)
    (hZ : Z ∈ neroJointRows ℓ c (fun i => 4*d i) (fun i => 3*d i) t k w R U) :
    ∃ h r e b : I → ℕ, (∀ i, (e i=0 ∨ e i=2) ∧ 4*h i+4*r i+e i+2*b i=4*d i) ∧
    ∃ tail : I → Fin 4, ∀ (tag : NeroJointPairs b → Fin 4) (N : ℕ)
      (σ : (Σ a : NeroJointParts h r ⊕ NeroJointPairs b,
        Fin (neroPadSize (neroJointSizes h r e) a)) ≃ Fin N),
      (fun j => Z (g j)) ∈ neroGateModeColumns (m:=neroPadSize (neroJointSizes h r e))
        σ p q (neroPadTag (m:=neroJointSizes h r e)
          (fun a => neroActiveTag (e a.1) (tail a.1) a.2) tag)
        (Sum.elim Sigma.fst Sigma.fst) G F := by
  obtain ⟨h,r,e,b,count,tail,C,φ,mode,safe⟩ :=
    exceptionNeroGateOrderedAt w hw ℓ c d t k ht et hk R U hrows Z hZ
  refine ⟨h,r,e,b,count,tail,?_⟩
  intro tag N σ
  let active : ∀ a : NeroJointParts h r, Fin (neroJointSizes h r e a) → Fin 4 :=
    fun a => neroActiveTag (e a.1) (tail a.1) a.2
  let row := ∑ ω, C ω • neroBlockRow σ (neroPadRows w tag (φ ω))
  let port : NeroJointParts h r ⊕ NeroJointPairs b → I := Sum.elim Sigma.fst Sigma.fst
  obtain ⟨x,hx⟩ := (safe tag N σ).1
  rw [← hx]
  simp only [neroOrderedRead,LinearMap.coe_mk,AddHom.coe_mk,Fintype.sum_unique]
  refine exceptionNeroGateModeColumns (m:=neroPadSize (neroJointSizes h r e))
    σ p q (neroPadTag active tag) port G g hg F row ?_ ?_ (x ())
  · rw [hp,hq]
    exact exceptionNeroModePadded σ w active tag C φ mode
  · intro j
    have hmem := (safe tag N σ).2 (LinearMap.mem_range_self
      (neroOrderedRead (fun (_ : Unit) l => port (σ.symm l).1) (fun _ => row))
      (fun _ => Pi.single j 1))
    simpa only [neroOrderedRead,LinearMap.coe_mk,AddHom.coe_mk,Fintype.sum_unique] using hs _ hmem

#print axioms exceptionNeroGateMode
end Q484.Crystal
