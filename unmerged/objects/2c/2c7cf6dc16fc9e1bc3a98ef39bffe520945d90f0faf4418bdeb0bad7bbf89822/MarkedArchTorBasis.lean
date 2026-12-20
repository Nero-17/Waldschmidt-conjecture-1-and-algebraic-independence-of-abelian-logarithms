import Q484.HeightFull.MarkedUnitSectionLift
import Q484.HeightComplex.PoleTorus
import Q484.HeightComplex.MarkedPhysicalGalois
namespace Q484.HeightFull
open Q484.Height Q484.Height.MarkedProjection WeierstrassCurve.Affine
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
variable {I L F Z B : Type} [Field L] [Field F] [Algebra L F] [DecidableEq F]
  [AddCommGroup Z] [AddCommGroup B] {K : I → Type}
  {T : ∀ i, K i → Type} [∀ i j, AddCommGroup (T i j)]
local notation "Idx" => (I ⊕ (Bool × Fin 2))

theorem markedArchTorBasis (W : WeierstrassCurve.Affine L)
    (D : SigmaExtension (Point (W.baseChange F)) F)
    (aff : B →+ Point (W.baseChange F)) (base : Z →+ (I → B)) (mark : ∀ i, K i → B)
    (pr : ∀ i j, T i j →+ B) (lift : ∀ i j, Z →+ T i j)
    (κ : ∀ i j, (pr i j).ker ≃+ Additive Fˣ) (sec : ∀ i j, B → T i j)
    (hsec : ∀ i j a, pr i j (sec i j a) = a)
    (hl : ∀ i j v, pr i j (lift i j v) = base v i)
    (hμ : ∀ i k a b, κ i k ⟨sec i k a + sec i k b - sec i k (a+b), by
      change pr i k _ = 0
      rw [map_sub,map_add,hsec,hsec,hsec,sub_self]⟩ = D.μ (aff a) (aff b) (aff (mark i k)))
    (N : ℕ) [NeZero N] (vec : ZMod N → Z → (Bool → Fin 2 → B) → Idx → F) :
    let tor := hpMarkedTor (R := ZMod N) pr κ sec hsec (fun i j => lift i j)
    let coords := gridPhysicalFamily W base mark aff ZMod.val N vec tor
    ∃ f : ∀ i j, Z →+ D.Point (aff (marks mark i j)),
      (∀ (i : I) (j : K i) v, (f (.inl i) j v).base = aff (base v i)) ∧
      (∀ r v Y i j, tor r v Y i j = ((f i j v).value.toMul : F)) ∧
      ∀ r v Y i j, (coords r v Y).Y i j =
        gridParameter W (aff (marks mark i j)) * ((f i j v).value.toMul : F) := by
  intro tor coords
  let f : ∀ i j, Z →+ D.Point (aff (marks mark i j)) :=
    fun i => match i with
      | .inl a => fun j =>
        (D.sectionLift (aff (mark a j)) (pr a j) (κ a j) (sec a j) (hsec a j)
          aff (hμ a j)).comp (lift a j)
      | .inr _ => fun j => Empty.elim j
  have ht : ∀ r v Y i j, tor r v Y i j = ((f i j v).value.toMul : F) := by
    intro r v Y i j
    cases i with
    | inl i => rfl
    | inr _ => exact Empty.elim j
  refine ⟨f,?_,ht,?_⟩
  · intro i j v
    exact congrArg aff (hl i j v)
  · intro r v Y i j
    rw [← ht r v Y i j]
    rfl

#print axioms markedArchTorBasis
end Q484.HeightFull

