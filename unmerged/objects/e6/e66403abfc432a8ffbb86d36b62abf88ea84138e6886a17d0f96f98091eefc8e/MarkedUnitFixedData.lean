import Q484.HeightFull.MarkedUnitLocalTotal
import Q484.HeightFull.MarkedUnitWeight

namespace Q484.HeightFull
open Q484.Height.MarkedUnit Q484.Local Real NumberField
open scoped Classical
variable {K G : Type} [Field K] [CharZero K] [AddCommGroup G] {g₂ g₃ : K}

theorem markedFixedValue_finite (q : (markedShort g₂ g₃).Point)
    (t : Fin 3 → (markedShort g₂ g₃).Point) (Dset : Set (markedShort g₂ g₃).Point)
    (hD : Dset.Finite) : {z | MarkedFixedValue q t Dset z}.Finite := by
  refine ((((hD.image markedX).union ((slopeWindow q t).finite_toSet.image markedX)).insert
    (markedY q)⁻¹).insert g₃ |>.insert (g₂/4)).subset ?_
  intro z hz
  simp only [Set.mem_insert_iff,Set.mem_union,Set.mem_image,Finset.mem_coe]
  rcases hz with h|h|h|h|⟨w,hw,_,eq⟩
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr (.inl h))
  · exact .inr (.inr (.inr (.inl h)))
  · exact .inr (.inr (.inr (.inr ⟨w,hw,eq⟩)))

variable (p : G →+ (markedShort g₂ g₃).Point) (κ : p.ker ≃+ Additive Kˣ)
    (W : (markedShort g₂ g₃).Point → G) (hW : ∀ x, p (W x) = x)
    (a : Fin 4 → (markedShort g₂ g₃).Point)
    (d : Fin 4 → Fin 4 → Fin 4 → Fin 4 → (markedShort g₂ g₃).Point) (Y₀ : G)

theorem markedFixedUnit_finite : {z | MarkedFixedUnit p κ W hW a d Y₀ z}.Finite := by
  refine ((Set.finite_range (fun i => sectionUnit p κ (translatedSection W)
    (translatedSection_proj p W hW) (a i) Y₀)).union
    (Set.finite_range (fun b : Fin 4 × Fin 4 × Fin 4 × Fin 4 =>
      sectionConstant p κ W hW (a b.1) (a b.2.1) (a b.2.2.1)
        (d b.1 b.2.1 b.2.2.1 b.2.2.2)))).subset ?_
  intro z hz
  rcases hz with h|⟨i,j,k,r,h⟩
  · exact .inl h
  · exact .inr ⟨(i,j,k,r),h⟩

theorem markedFixedData [NumberField K] (q : (markedShort g₂ g₃).Point)
    (t : Fin 3 → (markedShort g₂ g₃).Point) (Dset : Set (markedShort g₂ g₃).Point)
    (hD : Dset.Finite) :
    ∃ H : ℝ, 0 ≤ H ∧ ∀ (F : Type) [Field F] [NumberField F] [Algebra K F],
      ∃ (f : FinitePlace F → ℝ) (g : InfinitePlace F → ℝ),
        (∀ v, 0 ≤ f v) ∧ (∀ v, 0 ≤ g v) ∧ (∀ s, coefficientCost s f g ≤ H) ∧
        (∀ (v : FinitePlace F) z, MarkedFixedUnit p κ W hW a d Y₀ z →
          |modulus v.val (Units.map (algebraMap K F).toMonoidHom z)| ≤ f v) ∧
        (∀ (v : InfinitePlace F) z, MarkedFixedUnit p κ W hW a d Y₀ z →
          |modulus (NumberField.place v.embedding)
            (Units.map (algebraMap K F).toMonoidHom z)| ≤ g v) ∧
        (∀ (v : FinitePlace F) z, MarkedFixedValue q t Dset z →
          v (algebraMap K F z) ≤ exp (f v)) ∧
        (∀ (v : InfinitePlace F) z, MarkedFixedValue q t Dset z →
          ‖v.embedding (algebraMap K F z)‖ ≤ exp (g v)) := by
  letI := (markedFixedValue_finite q t Dset hD).to_subtype
  letI := (markedFixedUnit_finite p κ W hW a d Y₀).to_subtype
  obtain ⟨H,hH,ext⟩ := finite_weight
    (fun z : {z | MarkedFixedValue q t Dset z} => z.val)
    (fun z : {z | MarkedFixedUnit p κ W hW a d Y₀ z} => z.val)
  refine ⟨H,hH,?_⟩
  intro F _ _ _
  obtain ⟨f,g,hf,hg,cost,uf,ug,vf,vg⟩ := ext F
  exact ⟨f,g,hf,hg,cost,fun v z hz => uf v ⟨z,hz⟩,fun v z hz => ug v ⟨z,hz⟩,
    fun v z hz => vf v ⟨z,hz⟩,fun v z hz => vg v ⟨z,hz⟩⟩

#print axioms markedFixedData
end Q484.HeightFull
