import ZilberPink.AnalyticFunctions

/-!
# The sheaf of rings of locally holomorphic scalar functions
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

open TopologicalSpace CategoryTheory Opposite

namespace AnalyticFunctions

variable {B : TopCat.{0}} (H : AnalyticFunctions B) {U V : Opens B} {x : B}

def Allowed (f : U → ℂ) : Prop :=
  ∀ x : U, ∃ v ∈ H.ring x.val, ∀ᶠ y in 𝓝 x.val, ∀ hy : y ∈ U, f ⟨y,hy⟩ = v y

def predicate : TopCat.LocalPredicate (fun _ : B => ℂ) where
  pred := H.Allowed
  res i f hf x := by
    obtain ⟨v,hv,he⟩ := hf (i x)
    exact ⟨v,hv,he.mono fun y h hy => h (i.le hy)⟩
  locality f hf x := by
    obtain ⟨W,hw,i,hi⟩ := hf x
    obtain ⟨v,hv,he⟩ := hi ⟨x,hw⟩
    refine ⟨v,hv,?_⟩
    filter_upwards [W.isOpen.mem_nhds hw,he] with y hy he _
    exact he hy

def sections (U : Opens B) : Subring (U → ℂ) where
  carrier := {f | H.Allowed f}
  zero_mem' := fun x => ⟨0,(H.ring x).zero_mem,Eventually.of_forall fun _ _ => rfl⟩
  one_mem' := fun x => ⟨1,(H.ring x).one_mem,Eventually.of_forall fun _ _ => rfl⟩
  neg_mem' hf x := by
    obtain ⟨v,hv,he⟩ := hf x
    exact ⟨-v,(H.ring x).neg_mem hv,he.mono fun y h hy => congrArg Neg.neg (h hy)⟩
  add_mem' hf hg x := by
    obtain ⟨v,hv,he⟩ := hf x
    obtain ⟨w,hw,hs⟩ := hg x
    refine ⟨v+w,(H.ring x).add_mem hv hw,?_⟩
    filter_upwards [he,hs] with y he hs hy
    exact congrArg₂ (· + ·) (he hy) (hs hy)
  mul_mem' hf hg x := by
    obtain ⟨v,hv,he⟩ := hf x
    obtain ⟨w,hw,hs⟩ := hg x
    refine ⟨v*w,(H.ring x).mul_mem hv hw,?_⟩
    filter_upwards [he,hs] with y he hs hy
    exact congrArg₂ (· * ·) (he hy) (hs hy)

def presheaf : B.Presheaf CommRingCat where
  obj U := CommRingCat.of (H.sections U.unop)
  map i := CommRingCat.ofHom
    { toFun := fun f => ⟨fun x => f.1 (i.unop x),H.predicate.res i.unop f.1 f.2⟩
      map_zero' := rfl
      map_one' := rfl
      map_add' := fun _ _ => rfl
      map_mul' := fun _ _ => rfl }
  map_id _ := rfl
  map_comp _ _ := rfl

def sheaf : B.Sheaf CommRingCat :=
  ⟨H.presheaf,(TopCat.Presheaf.isSheaf_iff_isSheaf_comp (forget CommRingCat) _).mpr
    (TopCat.subpresheafToTypes.isSheaf H.predicate)⟩

/-- No function germs are lost or added by sheaf formation. -/
theorem test_iff_sections (v : B → ℂ) :
    H.test x v ↔ ∃ U : Opens B, x ∈ U ∧ v ∘ Subtype.val ∈ H.sections U := by
  constructor
  · intro h
    obtain ⟨S,hS,ho,hx⟩ := mem_nhds_iff.mp (H.eventually h)
    exact ⟨⟨S,ho⟩,hx,fun y => ⟨v,hS y.property,Eventually.of_forall fun _ _ => rfl⟩⟩
  rintro ⟨U,hx,h⟩
  obtain ⟨w,hw,he⟩ := h ⟨x,hx⟩
  refine H.congr hw ?_
  filter_upwards [U.isOpen.mem_nhds hx,he] with y hy he
  exact (he hy).symm

end AnalyticFunctions
end
end ZilberPink.Coordinates
