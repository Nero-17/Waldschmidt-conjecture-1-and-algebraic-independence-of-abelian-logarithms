import U10VectorGridAction
import Q484.MixedFull.CharacterShift
import Q484.CompareFull.TransportLabels
import Q484.Quant.Galois
import Q484.Upper.Tower

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical
namespace Q484.OneEquation
open Q484.Main Q484.Stopping Q484.Geometry Q484.Readout Q484.U3Common Q484.Mixed Q484.Smooth Matrix
open Q484.Quant Q484.Corners Q484.Tensor
noncomputable section
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 1000000

private theorem u10OrbitLift {F M : Type} [Field F] [NumberField F] [Field M] [NumberField M]
    [Algebra F M] [IsScalarTower ℚ F M] [Algebra F ℂ] [IsGalois F M]
    (σ τ : M →ₐ[F] ℂ) :
    ∃ gal : M ≃ₐ[F] M, τ.restrictScalars ℚ = orbitEmbedding (σ.restrictScalars ℚ) gal := by
  letI : Algebra M ℂ := σ.toRingHom.toAlgebra
  letI : IsScalarTower F M ℂ := IsScalarTower.of_algebraMap_eq fun x => (σ.commutes x).symm
  refine ⟨τ.restrictNormal' M, ?_⟩
  ext x
  exact (τ.restrictNormal_commutes M x).symm

variable {K : Type} [Field K] [NumberField K] {A : AbelianVariety K}
    (E : VectorExtension A) {n : ℕ}
    (Ω : Type) [Field Ω] [Algebra K Ω] [CharZero Ω] [IsAlgClosed Ω]
    [Algebra K ℂ] (R : E.points) (per : Periods E R n)
    (N : ℕ) [NeZero N] (L : IntermediateField K Ω)

theorem u10OrbitFrequencyTransport [FiniteDimensional K L] [IsGalois K L]
    (k d : ℕ) (β : Type) [Fintype β] (σ₀ : L →ₐ[ℚ] ℂ)
    (chars : SameLevelCharacters N k d β σ₀.toRingHom)
    (reps : Finset (L →ₐ[ℚ] ℂ))
    (hσ : σ₀ ∈ reps) (e : Fin d ≃ Letter (Fin n ⊕ Empty))
    (Q : ↥reps → fieldRows E.total L)
    (a : ↥reps → (Fin n → ZMod N) →+ fieldRows E.total L)
    (rows : ∀ ρ : ↥reps, U10PeriodRow E Ω R per N L ρ.val (Q ρ) (a ρ))
    (rel : ∀ ρ τ : ↥reps, GridRelabel (Q ρ) (Q τ) (a ρ) (a τ))
    (hreps : ∀ ρ, ρ ∈ reps ↔ ∃ τ : L →ₐ[K] ℂ, τ.restrictScalars ℚ = ρ)
    (S : AddSubgroup ((Fin k → Fin d) → ZMod N)) :
    letI := Q484.Upper.towerNumberField K L
    let G := Multiplicative (Fin d → ZMod N)
    let q : Fin k × β → G → Fin d → ZMod N := divisionQ
    ∃ (ζ : L) (χ : Fin k × β → G → G →* Lˣ),
      σ₀ ζ = ZMod.stdAddChar (1 : ZMod N) ∧ ζ ^ N = 1 ∧
      (∀ r, Function.Bijective (q r)) ∧ (∀ r, Function.Injective (χ r)) ∧
      (∀ r x y, q r (x*y) = q r x + q r y) ∧
      (∀ r x y, χ r (x*y) = χ r x * χ r y) ∧
      (∀ r x y, (χ r x y : L) = ζ ^ (dotProduct (q r x) y.toAdd).val) ∧
      (∀ ρ τ : ↥reps, GridRelabel (Q ρ) (Q τ) (a ρ) (a τ)) ∧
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
        ∀ ρ : ↥reps, U10VectorPeriodRow E Ω R per N L ρ.val (Q ρ) (a ρ) ∧
        ∃ (gal : L ≃ₐ[K] L) (κ : (ZMod N)ˣ),
          ρ.val = orbitEmbedding σ₀ gal ∧
          (∀ δ : L ≃ₐ[K] L, ρ.val = orbitEmbedding σ₀ δ → δ = gal) ∧
          ρ.val ζ = ZMod.stdAddChar κ.val ∧
          (∀ r x y (s : ℤ), ρ.val ((χ r x y : L) ^ s) =
            ZMod.stdAddChar (κ.val * dotProduct (q r x) y.toAdd) ^ s) ∧
          let g := reindexUnit e (act gal)
          let q' := globalFrequencies κ (↑g⁻¹) q
          (∀ p, g.val.mulVec (row p ∘ e) = row (perm gal p) ∘ e) ∧
          (∃ l : Subtype (allowedLabels β (S : Set ((Fin k → Fin d) → ZMod N))) ≃
            Subtype (allowedLabels β (relabelGroup g S : Set ((Fin k → Fin d) → ZMod N))),
            ∀ z, (l z).val = globalRelabel κ g.val z.val) ∧
          ∀ r, ∃ h : Function.Bijective (q' r),
            (∀ x j, ∑ i, q' r x i * g.val i j = κ.val * q r x j) ∧
            (∀ x p (s : ℤ),
              ρ.val ((χ r x (Multiplicative.ofAdd (row p ∘ e)) : L) ^ s) =
              ZMod.stdAddChar (dotProduct (q' r x) (row (perm gal p) ∘ e)) ^ s) ∧
            ∀ (u : Fin d → ZMod N) (z : ZMod N) (w : (Fin n ⊕ Empty) → ZMod N)
                (B : (Fin n ⊕ Empty) → (Fin n ⊕ Empty) → ZMod N),
              ρ.val (globalShiftChar (χ r) (q' r) h u
                (Multiplicative.ofAdd (ringColumns (z,w,B) ∘ e)) : L) =
              ZMod.stdAddChar (dotProduct u (ringColumns (z,
                torsionAction label hi ho gal w + z • shiftLabel label ho P hf gal,
                fun j => torsionAction label hi ho gal (B j)) ∘ e)) := by
  letI := Q484.Upper.towerNumberField K L
  intro G q
  obtain ⟨ζ,χ,hζ,hN,bj,inj,add,mul,value,relabel,family,base⟩ :=
    u10VectorGridAction E Ω R per N L k d β σ₀ chars reps hσ e Q a rows rel
  refine ⟨ζ,χ,hζ,hN,bj,inj,add,mul,value,relabel,?_⟩
  intro ρ₀ P label
  letI := vectorAction E Empty L
  obtain ⟨marked,hi,ho,hf,grid⟩ := base
  refine ⟨marked,hi,ho,hf,?_⟩
  intro perm act row ρ
  obtain ⟨hrow,κ,ζ',hk,_,_,_,_,_,phase,powers⟩ := family ρ
  obtain ⟨σ,h0⟩ := (hreps σ₀).mp hσ
  obtain ⟨τ,hτ⟩ := (hreps ρ.val).mp ρ.property
  obtain ⟨gal,hgal⟩ := u10OrbitLift σ τ
  rw [h0,hτ] at hgal
  refine ⟨hrow,gal,κ,hgal,fun δ hδ => orbitEmbedding_injective (F := K) σ₀ (hδ.symm.trans hgal),
    hk,powers,?_⟩
  intro g q'
  have move : ∀ p, g.val.mulVec (row p ∘ e) = row (perm gal p) ∘ e := (grid gal).2.1
  refine ⟨move,Q484.CompareFull.transport_labels κ g S β,?_⟩
  intro r
  have bij : Function.Bijective (q' r) :=
    globalFrequencies_bijective κ g.val (↑g⁻¹) q g.inv_mul r (bj r)
  have prod : ∀ x j, ∑ i, q' r x i * g.val i j = κ.val * q r x j :=
    globalFrequencies_mul κ g.val (↑g⁻¹) q g.inv_mul r
  have dot (x : G) (v : Fin d → ZMod N) :
      dotProduct (q' r x) (g.val *ᵥ v) = κ.val * dotProduct (q r x) v := by
    have eq : q' r x ᵥ* g.val = κ.val • q r x := funext (prod x)
    rw [dotProduct_mulVec,eq,smul_dotProduct,smul_eq_mul]
  refine ⟨bij,prod,?_,?_⟩
  · intro x p s
    rw [← move p,dot]
    exact powers r x (Multiplicative.ofAdd (row p ∘ e)) s
  · have hphase : ∀ x (v : Letter (Fin n ⊕ Empty) → ZMod N),
        ρ.val.toRingHom (χ r x (Multiplicative.ofAdd (v ∘ e)) : L) =
          ZMod.stdAddChar (dotProduct (q' r x) (act gal v ∘ e)) := by
      intro x v
      have hv : g.val *ᵥ (v ∘ e) = act gal v ∘ e := reindexUnit_mulVec e (act gal) v
      rw [← hv,dot]
      exact phase r x (Multiplicative.ofAdd (v ∘ e))
    exact divisionShiftColumns label hi ho P hf gal ρ.val.toRingHom (χ r) e (q' r) bij hphase

#print axioms u10OrbitFrequencyTransport
end
end Q484.OneEquation
