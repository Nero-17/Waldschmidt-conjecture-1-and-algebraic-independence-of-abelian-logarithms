import U10FixedComplexPeriodRow
import Q484.MixedFull.Character

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical
namespace Q484.OneEquation
open Q484.Geometry Q484.Readout Q484.U3Common Q484.Mixed Q484.Smooth Matrix
noncomputable section
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 1000000

private theorem fixedRootPrimitive {F : Type} [Field F] {N : ℕ} [NeZero N]
    (σ : F →+* ℂ) (z : F) (hz : σ z = ZMod.stdAddChar (1 : ZMod N)) :
    IsPrimitiveRoot z N := by
  have one : ZMod.stdAddChar (1 : ZMod N) = Complex.exp (2 * Real.pi * Complex.I / N) := by
    simpa using (ZMod.stdAddChar_coe (N := N) (1 : ℤ))
  have hs : IsPrimitiveRoot (σ z) N := by
    rw [hz,one]
    exact Complex.isPrimitiveRoot_exp N (NeZero.ne N)
  exact hs.of_map_of_injective σ.injective

private theorem fixedRootPower {F : Type} [Field F] {N : ℕ} [NeZero N]
    (σ ρ : F →+* ℂ) (ζ ζ₀ : F)
    (hζ : σ ζ = ZMod.stdAddChar (1 : ZMod N)) (hr : ζ ^ N = 1)
    (h₀ : ρ ζ₀ = ZMod.stdAddChar (1 : ZMod N)) :
    ∃ κ : (ZMod N)ˣ, ζ₀ ^ κ.val.val = ζ ∧ ρ ζ = ZMod.stdAddChar κ.val := by
  have p := fixedRootPrimitive ρ ζ₀ h₀
  have q := fixedRootPrimitive σ ζ hζ
  obtain ⟨b,lt,eq⟩ := p.eq_pow_of_pow_eq_one hr
  have cop : b.Coprime N := (p.pow_iff_coprime (NeZero.pos N) b).mp (by rw [eq]; exact q)
  let κ := ZMod.unitOfCoprime b cop
  have val : κ.val.val = b := by
    rw [show κ.val = (b : ZMod N) from ZMod.coe_unitOfCoprime b cop,ZMod.val_natCast_of_lt lt]
  have powers (t : ℕ) : ZMod.stdAddChar (1 : ZMod N) ^ t = ZMod.stdAddChar (t : ZMod N) := by
    induction t with
    | zero => simp [AddChar.map_zero_eq_one]
    | succ t ih => rw [pow_succ,ih,Nat.cast_succ,AddChar.map_add_eq_mul]
  have root : ζ₀ ^ κ.val.val = ζ := by rw [val,eq]
  refine ⟨κ,root,?_⟩
  rw [← root,map_pow,h₀,powers,ZMod.natCast_zmod_val]

variable {K : Type} [Field K] [NumberField K] {A : AbelianVariety K}
    (E : VectorExtension A) {n : ℕ}
    (Ω : Type) [Field Ω] [Algebra K Ω] [CharZero Ω] [IsAlgClosed Ω]
    [Algebra K ℂ] (L : IntermediateField K Ω)
    [fixed : Algebra Ω ℂ] [tower : IsScalarTower K Ω ℂ]

/- U10FixedRowOrbitPolynomial, fixed-row relabeling before UniformPhysicalCosts
103–126. Feed the actual period rows, complete representatives and GridRelabel
from U10. Instantiate the final universal clause with the original ζ, hr and
the character evaluations of the orbit family. Use ρ₀, Q₀, label and the six
row witnesses below at the original uniformRowsAt call. Its chart, polynomial
and RawOrbit obligations remain with U10. No equality of σ₀ and ρ₀ is used. -/
theorem u10FixedRowCharacterPower (R : E.points) (per : Periods E R n)
    (m k p d : ℕ) [NeZero (m^(k+1))] (hp : ¬ p ∣ m^(k+1))
    (β : Type) (σ₀ : L →ₐ[ℚ] ℂ) (imag : K)
    (hbase : ∀ z : K, σ₀ (algebraMap K L z) = algebraMap K ℂ z)
    (him : σ₀ (algebraMap K L imag) = Complex.I)
    (chars : SameLevelCharacters (m^(k+1)) (k+1) d β σ₀.toRingHom)
    (reps : Finset (L →ₐ[ℚ] ℂ))
    (complete : ∀ ρ, ρ ∈ reps ↔ ∃ τ : L →ₐ[K] ℂ, τ.restrictScalars ℚ = ρ)
    (Q : ↥reps → fieldRows E.total L)
    (a : ↥reps → (Fin n → ZMod (m^(k+1))) →+ fieldRows E.total L)
    (rows : ∀ ρ : ↥reps, U10PeriodRow E Ω R per (m^(k+1)) L ρ.val (Q ρ) (a ρ))
    (rel : ∀ ρ τ : ↥reps, GridRelabel (Q ρ) (Q τ) (a ρ) (a τ)) :
    let N := m^(k+1)
    let G := Multiplicative (Fin d → ZMod N)
    let q : Fin (k+1) × β → G → Fin d → ZMod N := divisionQ
    let expE := per.exp.comp per.e.toLinearMap.toAddMonoidHom
    let u₀ := Sum.elim (per.e.symm per.u) (complexTorusFrame.symm (0 : Empty → ℂ))
    ¬ p ∣ N ∧ ∃ ρ₀ : ↥reps,
      (∀ z : L, ρ₀.val z = algebraMap Ω ℂ (z : Ω)) ∧
      (∀ z : K, ρ₀.val (algebraMap K L z) = algebraMap K ℂ z) ∧
      ρ₀.val (algebraMap K L imag) = Complex.I ∧
      ∃ ζ₀ : L, ρ₀.val ζ₀ = ZMod.stdAddChar (1 : ZMod N) ∧ ζ₀ ^ N = 1 ∧
      let Q₀ : vectorPoints E Empty L := (Q ρ₀,0)
      let label := u10VectorLabel E (a ρ₀)
      N • Q₀ = vectorMarked E Empty (R,0) ∧
      vectorEmbedding E Empty (towerPoints K Ω ℂ E.total) (algebraMap Ω ℂ)
        (vectorTower E Empty L Ω Q₀) = complexProductExp expE ((N : ℂ)⁻¹ • u₀) ∧
      (∀ w, vectorEmbedding E Empty (towerPoints K Ω ℂ E.total) (algebraMap Ω ℂ)
        (vectorTower E Empty L Ω (label w)) = periodValue (complexProductExp expE) N w) ∧
      Function.Injective label ∧ (∀ y, N • y = 0 → ∃ w, label w = y) ∧
      (∀ g : L ≃ₐ[K] L, vectorAct E Empty g (N • Q₀) = N • Q₀) ∧
      ∃ χ₀ : Fin (k+1) × β → G → G →* Lˣ,
        (∀ r, Function.Injective (χ₀ r)) ∧
        (∀ r x y, χ₀ r (x*y) = χ₀ r x * χ₀ r y) ∧
        (∀ r x y, (χ₀ r x y : L) = ζ₀ ^ (dotProduct (q r x) y.toAdd).val) ∧
        ∀ ζ : L, σ₀ ζ = ZMod.stdAddChar (1 : ZMod N) → ζ ^ N = 1 →
          ∃ κ₀ : (ZMod N)ˣ, ζ₀ ^ κ₀.val.val = ζ ∧ ρ₀.val ζ = ZMod.stdAddChar κ₀.val ∧
            ∀ χ : Fin (k+1) × β → G → G →* Lˣ,
              (∀ r x y, (χ r x y : L) = ζ ^ (dotProduct (q r x) y.toAdd).val) →
              ∀ r x y, (χ r x y : L) = (χ₀ r x y : L) ^ κ₀.val.val := by
  intro N G q expE u₀
  obtain ⟨hp',ρ₀,ext,base,im,ζ₀,std,root,row⟩ :=
    u10FixedComplexPeriodRow E Ω L R per m k p d hp β σ₀ imag hbase him chars
      reps complete Q a rows rel
  refine ⟨hp',ρ₀,ext,base,im,ζ₀,std,root,?_⟩
  intro Q₀ label
  obtain ⟨mult,hdiv,hlab,hi,ho,hf⟩ := row
  obtain ⟨ψ,inj,mul,value⟩ := divisionCharacter (N := N) d ρ₀.val.toRingHom ζ₀ std root
  refine ⟨mult,hdiv,hlab,hi,ho,hf,fun _ => ψ,fun _ => inj,fun _ => mul,fun _ => value,?_⟩
  intro ζ hζ hr
  obtain ⟨κ₀,powEq,atRow⟩ :=
    fixedRootPower (N := N) σ₀.toRingHom ρ₀.val.toRingHom ζ ζ₀ hζ hr std
  refine ⟨κ₀,powEq,atRow,?_⟩
  intro χ hχ r x y
  change (χ r x y : L) = (ψ x y : L) ^ κ₀.val.val
  rw [hχ,value,← powEq,← pow_mul,← pow_mul,Nat.mul_comm κ₀.val.val]
  <;> rfl

#print axioms u10FixedRowCharacterPower
end
end Q484.OneEquation
