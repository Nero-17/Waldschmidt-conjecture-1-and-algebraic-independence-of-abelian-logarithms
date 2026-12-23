import U10VectorPeriodLabels
import Q484.MixedFull.Residue
import Q484.MixedFull.CharacterFrequency
import Q484.Mixed.Ordered
import Q484.Readout.FullGridPerm
import U10VectorRootRelabel

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical
namespace Q484.OneEquation
open Q484.Main Q484.Stopping Q484.Geometry Q484.Readout Q484.U3Common Q484.Mixed Q484.Smooth Matrix
noncomputable section
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 1000000

variable {K : Type} [Field K] [NumberField K] {A : AbelianVariety K}
    (E : VectorExtension A) {n : ℕ}
    (Ω : Type) [Field Ω] [Algebra K Ω] [CharZero Ω] [IsAlgClosed Ω]
    [Algebra K ℂ] (R : E.points) (per : Periods E R n)
    (N : ℕ) [NeZero N] (L : IntermediateField K Ω)

/-- The character family and the original root are common to all rows.
The standard root for each embedding belongs to the same intermediate field. -/
theorem u10VectorGridAction (k d : ℕ) (β : Type) (σ₀ : L →ₐ[ℚ] ℂ)
    (chars : SameLevelCharacters N k d β σ₀.toRingHom)
    (reps : Finset (L →ₐ[ℚ] ℂ))
    (hσ : σ₀ ∈ reps) (e : Fin d ≃ Letter (Fin n ⊕ Empty))
    (Q : ↥reps → fieldRows E.total L)
    (a : ↥reps → (Fin n → ZMod N) →+ fieldRows E.total L)
    (rows : ∀ ρ : ↥reps, U10PeriodRow E Ω R per N L ρ.val (Q ρ) (a ρ))
    (rel : ∀ ρ τ : ↥reps, GridRelabel (Q ρ) (Q τ) (a ρ) (a τ)) :
    let G := Multiplicative (Fin d → ZMod N)
    let q : Fin k × β → G → Fin d → ZMod N := divisionQ
    ∃ (ζ : L) (χ : Fin k × β → G → G →* Lˣ),
      σ₀ ζ = ZMod.stdAddChar (1 : ZMod N) ∧ ζ ^ N = 1 ∧
      (∀ r, Function.Bijective (q r)) ∧ (∀ r, Function.Injective (χ r)) ∧
      (∀ r x y, q r (x*y) = q r x + q r y) ∧
      (∀ r x y, χ r (x*y) = χ r x * χ r y) ∧
      (∀ r x y, (χ r x y : L) = ζ ^ (dotProduct (q r x) y.toAdd).val) ∧
      (∀ ρ τ : ↥reps, GridRelabel (Q ρ) (Q τ) (a ρ) (a τ)) ∧
      (∀ ρ : ↥reps, U10VectorPeriodRow E Ω R per N L ρ.val (Q ρ) (a ρ) ∧
        ∃ (κ : (ZMod N)ˣ) (ζ' : L),
          ρ.val ζ = ZMod.stdAddChar κ.val ∧
          ρ.val ζ' = ZMod.stdAddChar (1 : ZMod N) ∧
          ζ' ^ N = 1 ∧ ζ' ^ κ.val.val = ζ ∧
          (∀ (s : ℤ) (u : ZMod N), ρ.val ((ζ' ^ s) ^ u.val) = ZMod.stdAddChar u ^ s) ∧
          (∀ (s : ℤ) (u : ZMod N), ρ.val ((ζ ^ s) ^ u.val) =
            ZMod.stdAddChar (κ.val * u) ^ s) ∧
          (∀ r x y, ρ.val (χ r x y : L) =
            ZMod.stdAddChar (κ.val * dotProduct (q r x) y.toAdd)) ∧
          ∀ r x y (s : ℤ), ρ.val ((χ r x y : L) ^ s) =
            ZMod.stdAddChar (κ.val * dotProduct (q r x) y.toAdd) ^ s) ∧
      let ρ₀ : ↥reps := ⟨σ₀,hσ⟩
      let P : vectorPoints E Empty L := (Q ρ₀,0)
      let label := u10VectorLabel E (a ρ₀)
      letI := vectorAction E Empty L
      N • P = vectorMarked E Empty (R,0) ∧
      ∃ (hi : Function.Injective label)
        (ho : ∀ t, N • t = 0 → ∃ v, label v = t)
        (hf : ∀ g : L ≃ₐ[K] L, g • (N • P) = N • P),
        let perm := fullGridPerm label hi ho P hf
        let act := globalLetter label hi ho P hf
        let row := fun p : FullGrid (Fin n ⊕ Empty) N => globalRow p.1.val p.2.1 p.2.2
        ∀ g : L ≃ₐ[K] L,
          (∀ p, act g (row p) = row (perm g p)) ∧
          (∀ p, (reindexUnit e (act g)).val.mulVec (row p ∘ e) = row (perm g p) ∘ e) ∧
          (∀ (v : (Fin k → Fin d) → ZMod N) (w : Fin k → Fin d),
            Q484.Tensor.tensorRelabel k (reindexUnit e (act g)) v w =
              orderedTensor (ZMod N) (Letter (Fin n ⊕ Empty)) k (act g)
                (fun y => v (e.symm ∘ y)) (e ∘ w)) ∧
          ∀ (ℓ : ℕ) [Fact ℓ.Prime] (hd : ℓ ∣ N) (v : (Fin k → Fin d) → ZMod N),
            residueMap (Fin k → Fin d) hd
              (Q484.Tensor.tensorRelabel k (reindexUnit e (act g)) v) =
            rhoFin e k (galOrdered hd label hi ho P hf k) g
              (residueMap (Fin k → Fin d) hd v) := by
  intro G q
  obtain ⟨ζ,χ,hζ,hN,bj,inj,add,mul,value,relabel,family⟩ :=
    u10VectorRootRelabel E Ω R per N L k d β σ₀ chars reps Q a rows rel
  refine ⟨ζ,χ,hζ,hN,bj,inj,add,mul,value,relabel,family,?_⟩
  intro ρ₀ P label
  letI := vectorAction E Empty L
  obtain ⟨_,_,_,_,hi,ho,fixed,_,marked⟩ := (family ρ₀).1
  have hf : ∀ g : L ≃ₐ[K] L, g • (N • P) = N • P := fixed
  refine ⟨marked,hi,ho,hf,?_⟩
  intro perm act row g
  have grid (p : FullGrid (Fin n ⊕ Empty) N) : act g (row p) = row (perm g p) :=
    globalLetter_fullGridPerm label hi ho P hf g p
  refine ⟨grid,?_,reindexUnit_apply e (act g) k,?_⟩
  · intro p
    exact (reindexUnit_mulVec e (act g) (row p)).trans
      (congrArg (fun x : Letter (Fin n ⊕ Empty) → ZMod N => x ∘ e) (grid p))
  · intro ℓ prime hd v
    exact fin_residue e hd label hi ho P hf k g v

#print axioms u10VectorGridAction
end
end Q484.OneEquation
