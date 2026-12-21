import JQNSevenFraction
namespace Q484.Curve
variable {F S L : Type} [Field F] [CommRing S] [IsDomain S] [Field L] [fs : Algebra F S] [Algebra F L]
  [af : Algebra F (FractionRing S)]
  [st : @IsScalarTower F S (FractionRing S) fs.toSMul (inferInstance : Algebra S (FractionRing S)).toSMul af.toSMul]
  (x : S →ₐ[F] L) (t : S) (ht : Transcendental F (x t)) (h : Algebra.trdeg F S ≤ 1)
private theorem n7_tower_map {R K E : Type} [Field R] [CommRing K] [Field E]
    [Algebra R K] [Algebra K E] [Algebra R E] [IsScalarTower R K E] (a : R) :
    algebraMap K E (algebraMap R K a) = algebraMap R E a :=
  (IsScalarTower.algebraMap_apply R K E a).symm

noncomputable def n7_hit_fraction_alg : FractionRing S →ₐ[F] L :=
  { n7_hit_fraction x t ht h with
    commutes' := by
      intro a
      change n7_hit_fraction x t ht h (algebraMap F (FractionRing S) a) = algebraMap F L a
      have he : algebraMap S (FractionRing S) (algebraMap F S a) =
          algebraMap F (FractionRing S) a := by
        exact @n7_tower_map F S (FractionRing S) _ _ _ fs (inferInstance : Algebra S (FractionRing S)) af st a
      rw [← he, n7_hit_fraction_apply, x.commutes] }
theorem n7_hit_fraction_alg_const (a : F) :
    n7_hit_fraction_alg x t ht h (algebraMap F (FractionRing S) a) = algebraMap F L a :=
  (n7_hit_fraction_alg x t ht h).commutes a
theorem n7_hit_fraction_alg_apply (a : S) :
    n7_hit_fraction_alg x t ht h (algebraMap S (FractionRing S) a) = x a :=
  n7_hit_fraction_apply x t ht h a
theorem n7_hit_fraction_alg_div (a b : S) :
    n7_hit_fraction_alg x t ht h (algebraMap S (FractionRing S) a / algebraMap S (FractionRing S) b) = x a / x b :=
  n7_hit_fraction_div x t ht h a b
theorem n7_hit_fraction_alg_ker :
    RingHom.ker (n7_hit_fraction_alg x t ht h).toRingHom = ⊥ := by
  ext z
  rw [RingHom.mem_ker, Ideal.mem_bot]
  change n7_hit_fraction x t ht h z = 0 ↔ z = 0
  constructor
  · intro hz
    apply n7_hit_fraction_injective x t ht h
    rw [hz, map_zero]
  · rintro rfl
    exact map_zero _
end Q484.Curve

