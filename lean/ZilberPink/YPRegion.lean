import ZilberPink.YPTopology

/-!
# Path classes over simply connected neighborhoods

All extensions between fixed endpoints inside the same
neighborhood give the same path class. The label of a
class records its extension back to the chosen center.
-/

namespace ZilberPink.PathCover

open Set
open Path.Homotopic.Quotient

variable {X : Type*} [TopologicalSpace X] {z x y : X} {U : Set X}

theorem eq_of_range (hu : IsSimplyConnected U) (p q : Path x y)
    (hp : range p ⊆ U) (hq : range q ⊆ U) : mk p = mk q := by
  have hs : range (p.trans q.symm) ⊆ U := by
    rw [Path.trans_range,Path.symm_range]
    exact union_subset hp hq
  obtain ⟨H,_⟩ := (isSimplyConnected_iff_exists_homotopy_refl_forall_mem.mp hu).2 x
    (p.trans q.symm) fun t => hs ⟨t,rfl⟩
  have he : (mk p).trans (mk q).symm = refl x :=
    Path.Homotopic.Quotient.eq.mpr ⟨H⟩
  simpa only [trans_assoc,symm_trans,trans_refl,refl_trans] using congrArg (fun c => c.trans (mk q)) he

def HasBasis (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ (U : Set X), IsOpen U → ∀ x ∈ U, ∃ V ⊆ U, IsOpen V ∧ x ∈ V ∧ IsSimplyConnected V

structure Region (x : X) where
  carrier : Set X
  mem : x ∈ carrier
  isOpen : IsOpen carrier
  simple : IsSimplyConnected carrier

structure Fiber (z x : X) where
  path : Path.Homotopic.Quotient z x

instance : TopologicalSpace (Fiber z x) := ⊥

instance : DiscreteTopology (Fiber z x) := ⟨rfl⟩

namespace Region

variable (D : Region x)

abbrev domain (z : X) : Set (Total z) := Total.proj ⁻¹' D.carrier

noncomputable def route (y : D.carrier) : Path x y.val :=
  (D.simple.isPathConnected.joinedIn x D.mem y y.property).somePath

theorem route_mem (y : D.carrier) : range (D.route y) ⊆ D.carrier := by
  rintro _ ⟨t,rfl⟩
  exact JoinedIn.somePath_mem _ t

theorem route_trans (p q : D.carrier) (γ : Path p.val q.val) (h : range γ ⊆ D.carrier) :
    (Path.Homotopic.Quotient.mk (D.route p)).trans (Path.Homotopic.Quotient.mk γ) = Path.Homotopic.Quotient.mk (D.route q) := by
  rw [← mk_trans]
  apply eq_of_range D.simple _ _ _ (D.route_mem q)
  rw [Path.trans_range]
  exact union_subset (D.route_mem p) h

noncomputable def localEquiv (z : X) : D.domain z ≃ D.carrier × Fiber z x where
  toFun p := (⟨p.val.proj,p.property⟩,⟨p.val.path.trans (Path.Homotopic.Quotient.mk (D.route ⟨p.val.proj,p.property⟩)).symm⟩)
  invFun p := ⟨⟨p.1.val,p.2.path.trans (Path.Homotopic.Quotient.mk (D.route p.1))⟩,p.1.property⟩
  left_inv p := by
    apply Subtype.ext
    change Total.mk _ ((p.val.path.trans _).trans _) = p.val
    rw [trans_assoc,symm_trans,trans_refl]
  right_inv p := by
    apply Prod.ext
    · rfl
    change Fiber.mk ((p.2.path.trans _).trans _) = p.2
    rw [trans_assoc,trans_symm,trans_refl]

theorem extend_section (s : Fiber z x) (p q : D.carrier) (γ : Path p.val q.val) (h : range γ ⊆ D.carrier) :
    extend ((D.localEquiv z).symm (p,s)).val γ = ((D.localEquiv z).symm (q,s)).val := by
  change Total.mk _ ((s.path.trans (Path.Homotopic.Quotient.mk (D.route p))).trans (Path.Homotopic.Quotient.mk γ)) =
    Total.mk _ (s.path.trans (Path.Homotopic.Quotient.mk (D.route q)))
  rw [trans_assoc,D.route_trans p q γ h]

end Region
end ZilberPink.PathCover
