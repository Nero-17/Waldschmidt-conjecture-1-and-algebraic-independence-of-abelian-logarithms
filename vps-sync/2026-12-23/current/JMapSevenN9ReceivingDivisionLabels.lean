import JMapSevenN9ReceivingOffsetCoherence
import U10VectorPeriodLabels
import Q484.Mixed.AvailComponents
import Q484.Division.ReceivingSplit

open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain
open scoped CategoryTheory.MonObj Classical Fin.CommRing NumberField
namespace Q484.Local
open Q484.Geometry Q484.Division Q484.Readout Q484.U3Common Q484.OneEquation Q484.Mixed
noncomputable section
set_option maxHeartbeats 12000000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 1000000

variable {n N : ℕ} [NeZero N]
variable {K : Type} [Field K] {A : AbelianVariety K} (E : VectorExtension A)

private theorem n9RecvComp {D B C : Type} [Field D] [Field B] [Field C]
    [Algebra K D] [Algebra K B] [Algebra K C]
    (σ : D →ₐ[K] B) (incB : B →ₐ[K] C) (P : E.ambientPoints D) :
    receivingPoints E (incB.comp σ) P = receivingPoints E incB (receivingPoints E σ P) := by
  have eq : receivingArrow (incB.comp σ) = receivingArrow incB ≫ receivingArrow σ := by
    apply Over.OverMorphism.ext
    change Spec.map (CommRingCat.ofHom (incB.comp σ).toRingHom) =
      Spec.map (CommRingCat.ofHom incB.toRingHom) ≫ Spec.map (CommRingCat.ofHom σ.toRingHom)
    rw [← Spec.map_comp] <;> rfl
  change Additive.ofMul (receivingArrow (incB.comp σ) ≫ P.toMul) =
    Additive.ofMul (receivingArrow incB ≫ receivingArrow σ ≫ P.toMul)
  rw [eq, Category.assoc]

private theorem n9DivisionRow [NumberField K] [Algebra K ℂ]
    (Ω : Type) [Field Ω] [Algebra K Ω] [CharZero Ω] [IsAlgClosure K Ω]
    [IsAlgClosed Ω] [IsGalois K Ω] (R : E.points) (per : Periods E R n)
    (L : IntermediateField K Ω) [NumberField L] (ρ : L →ₐ[ℚ] ℂ)
    (Q : fieldRows E.total L) (a : (Fin n → ZMod N) →+ fieldRows E.total L)
    (row : U10PeriodRow E Ω R per N L ρ Q a)
    (labels : U10VectorPeriodRow E Ω R per N L ρ Q a)
    (hM : A.MilneFiniteFlat) {B : Type} [Field B] [Algebra K B]
    (σ : L →ₐ[K] B) (z : E.ambientPoints B)
    (hz : N • z = restrictPoints E.total (fieldPointArrow K B) R) :
    (∃! v, receivingPoints E σ Q - receivingPoints E σ (a v) = z) ∧
    ∀ (j : ℕ) (Y : E.ambientPoints B), N • Y = j • restrictPoints E.total (fieldPointArrow K B) R →
      ∃! v, Y = j • z + receivingPoints E σ (a v) := by
  obtain ⟨al,tw,_,hlab,_,onto,_⟩ := labels
  letI : Algebra Ω ℂ := al
  letI : IsScalarTower K Ω ℂ := tw
  let expE := per.exp.comp per.e.toLinearMap.toAddMonoidHom
  have ker : ∀ z, expE z = 0 ↔ ∀ i, ∃ b : ℤ, z i = b := per.integral
  have full := avail_from_labels E L expE (per.onto.comp per.e.surjective) ker
    (u10VectorLabel E a) hlab
  have avail := (avail_components E Empty L (u10VectorLabel E a) full).2.1
  have hi : Function.Injective a := by
    intro b c h
    have eq : gridPoint Q a (0,b,0) = gridPoint Q a (0,c,0) := by
      apply Subtype.ext
      simp only [gridPoint,h]
    exact congrArg (fun x : FullGrid (Fin n) N => x.2.1) (row.2.1.1 eq)
  have ho (y : E.ambientPoints L) (hy : N • y = 0) : ∃ v, a v = y := by
    obtain ⟨v,hv⟩ := onto (y,0) (Prod.ext hy (smul_zero N))
    exact ⟨fun i => v (.inl i),congrArg Prod.fst hv⟩
  let C := AlgebraicClosure B
  letI : Algebra K C := ((algebraMap B C).comp (algebraMap K B)).toAlgebra
  letI : CharZero C := charZero_of_injective_algebraMap (algebraMap K C).injective
  let incB : B →ₐ[K] C := { algebraMap B C with commutes' := fun _ => rfl }
  let jΩ : Ω →ₐ[K] C := IsAlgClosed.lift
  letI : Algebra Ω C := jΩ.toRingHom.toAlgebra
  -- Infer the scalar actions from these algebra maps. The closure also
  -- carries a separate scalar action through B.
  letI tower := IsScalarTower.of_algebraMap_eq (R := K) (S := Ω) (A := C)
    (fun x => (jΩ.commutes x).symm)
  have hz' : N • receivingPoints E incB z = restrictPoints E.total (fieldPointArrow K C) R := by
    rw [← map_nsmul,hz]
    exact restrict_base E (receivingArrow incB) R
  obtain ⟨off,allRows⟩ := Q484.Division.receiving_rows E Ω hM (NeZero.pos N) avail a hi ho
    (incB.comp σ) R Q row.1 _ hz'
  have descend (y : E.ambientPoints B)
      (h : ∃! v, receivingPoints E (incB.comp σ) (a v) = receivingPoints E incB y) :
      ∃! v, receivingPoints E σ (a v) = y := by
    obtain ⟨v,hv,uniq⟩ := h
    refine ⟨v, receivingPoints_injective E incB ((n9RecvComp E σ incB (a v)).symm.trans hv),?_⟩
    intro u hu
    exact uniq u ((n9RecvComp E σ incB (a u)).trans (congrArg (receivingPoints E incB) hu))
  constructor
  · obtain ⟨d,hd,uniq⟩ := descend (receivingPoints E σ Q - z) (by
      rw [map_sub,← n9RecvComp E σ incB Q]
      exact off)
    have ed : receivingPoints E σ Q - receivingPoints E σ (a d) = z := by
      rw [hd,sub_sub_cancel]
    refine ⟨d,ed,?_⟩
    intro b hb
    change receivingPoints E σ Q - receivingPoints E σ (a b) = z at hb
    apply uniq
    change receivingPoints E σ (a b) = receivingPoints E σ Q - z
    rw [← hb,sub_sub_cancel]
  · intro j Y hY
    have hy : N • receivingPoints E incB Y = j • restrictPoints E.total (fieldPointArrow K C) R := by
      rw [← map_nsmul,hY,map_nsmul]
      exact congrArg (fun x => j • x) (restrict_base E (receivingArrow incB) R)
    obtain ⟨v,hv,uniq⟩ := descend (Y-j • z) (by
      rw [map_sub,map_nsmul]
      exact allRows j _ hy)
    have ev : Y = j • z + receivingPoints E σ (a v) := by
      rw [hv]
      abel
    refine ⟨v,ev,?_⟩
    intro u hu
    change Y = j • z + receivingPoints E σ (a u) at hu
    apply uniq
    change receivingPoints E σ (a u) = Y - j • z
    rw [hu]
    abel

theorem n9ReceivingDivisionLabels [NumberField K] [Algebra K ℂ]
    (Ω : Type) [Field Ω] [Algebra K Ω] [CharZero Ω] [IsAlgClosure K Ω]
    [IsAlgClosed Ω] [IsGalois K Ω] (R : E.points) (per : Periods E R n)
    (L : IntermediateField K Ω) [NumberField L] (reps : Finset (L →ₐ[ℚ] ℂ))
    (Q : ↥reps → fieldRows E.total L)
    (a : ↥reps → (Fin n → ZMod N) →+ fieldRows E.total L)
    (rows : ∀ i : ↥reps, U10PeriodRow E Ω R per N L i.val (Q i) (a i))
    (rel : ∀ i j, GridRelabel (Q i) (Q j) (a i) (a j))
    (p : ℕ) [Fact p.Prime] (v₀ : Ideal (𝓞 K)) [v₀.IsMaximal]
    [v₀.LiesOver (Ideal.span {(p : ℤ)})]
    (u : ↥(receivingPlaces L v₀)) (hM : A.MilneFiniteFlat) :
    let v := (receivingIndex L v₀).symm u
    let B := receiveField L p v₀ v
    letI : Algebra K B := ((algebraMap L B).comp (algebraMap K L)).toAlgebra
    let σ : L →ₐ[K] B := { algebraMap L B with commutes' := fun _ => rfl }
    let r := receivingPoints E σ
    let R_B := restrictPoints E.total (fieldPointArrow K B) R
    ∀ z : E.ambientPoints B, N • z = R_B →
    (∃! d : ↥reps → (Fin n → ZMod N), ∀ ρ, r (Q ρ) - r (a ρ (d ρ)) = z) ∧
    (∀ (j : ℕ) (Y : E.ambientPoints B), N • Y = j • R_B →
       ∀ ρ, ∃! v, Y = j • z + r (a ρ v)) ∧
    ∀ d : ↥reps → (Fin n → ZMod N), (∀ ρ, r (Q ρ) - r (a ρ (d ρ)) = z) →
      (∀ τ, N9OffsetFamily E σ Q a τ (d τ)) ∧
      ∀ i j w (T : (Fin n → ZMod N) ≃+ (Fin n → ZMod N)), a i w = Q j - Q i →
        (∀ v, a i (T v) = a j v) → d i = T (d j) - w := by
  intro v B σ r R_B z hz
  letI : Algebra K B := ((algebraMap L B).comp (algebraMap K L)).toAlgebra
  obtain ⟨vec,rel'⟩ := u10VectorPeriodLabelsAll E Ω R per N L reps Q a rows rel
  have facts := fun ρ : ↥reps => n9DivisionRow E Ω R per L ρ.val (Q ρ) (a ρ)
    (rows ρ) (vec ρ) hM σ z hz
  choose d hd using fun ρ => (facts ρ).1.exists
  refine ⟨⟨d,hd,fun e he => funext fun ρ => (facts ρ).1.unique (he ρ) (hd ρ)⟩,
    fun j Y hY ρ => (facts ρ).2 j Y hY,?_⟩
  intro e he
  have coherent : ∀ τ, N9OffsetFamily E σ Q a τ (e τ) := fun τ => n9ReceivingOffsetCoherence E Ω R per L reps Q a rows rel' p v₀ u τ (e τ)
  refine ⟨coherent,?_⟩
  intro i j w T hw ht
  obtain ⟨d',_,_,uniq,changeRow,_⟩ := coherent j
  have eq : e = d' := uniq e (fun ρ => (he ρ).trans (he j).symm)
  rw [eq]
  exact (changeRow i j w T hw ht).1

#print axioms n9ReceivingDivisionLabels
end
end Q484.Local
