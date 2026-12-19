import ZilberPink.GaloisPacketMarking

namespace ZilberPink.Trace.Markings

open RiemannCover GaloisPacket IntermediateField Set Function Module
open scoped Topology
noncomputable section

variable {W F H D T Γ : Type*} [Group W] [Group F] [TopologicalSpace F] [Group Γ]
    [Fintype D] [DecidableEq D] [Fintype T] (M : Markings W F H D T Γ)
    {E : SubfieldQ} (p : E.fixingSubgroup →* M.kernel) (x : M.State) (m : ℕ)

namespace PacketField
open Matrix
variable {M p x m} (A : M.PacketField p x m)

def toStabilizer : A.K.fixingSubgroup →* M.stabilizer p x m where
  toFun g :=
    let k : E.fixingSubgroup := ⟨g.val,fixingSubgroup_le A.base g.property⟩
    ⟨k,(A.mem_iff k).mp g.property⟩
  map_one' := rfl
  map_mul' _ _ := rfl

theorem continuous_toStabilizer : Continuous A.toStabilizer :=
  Topology.IsInducing.subtypeVal.continuous_iff.mpr
    (Topology.IsInducing.subtypeVal.continuous_iff.mpr continuous_subtype_val)

def action : A.K.fixingSubgroup →* MulAut F := (M.acting p x m).comp A.toStabilizer

private def toSemidirect : SemidirectProduct F A.K.fixingSubgroup A.action →*
    SemidirectProduct F (M.stabilizer p x m) (M.acting p x m) :=
  SemidirectProduct.map (MonoidHom.id _) A.toStabilizer fun _ => rfl

/-- The arithmetic group is now the group fixing the number field of the reduced marking. -/
theorem extension (ha : ∀ a : W, Continuous (fun g => M.α (p g : Γ) (M.ι a))) :
    ∃ L : SemidirectProduct F A.K.fixingSubgroup A.action →* Matrix D D (ZMod (2^m)),
      (∀ a, L (SemidirectProduct.inl a) = (M.level m x).P a) ∧
      (∀ g, FixesColumn M.e (L (SemidirectProduct.inr g)) ∧
        (M.level m x).row ᵥ* L (SemidirectProduct.inr g) = (M.level m x).row) ∧
      Continuous (fun t : F × A.K.fixingSubgroup =>
        L (SemidirectProduct.inl t.1 * SemidirectProduct.inr t.2)) ∧
      ∀ (k : ℕ), k ≤ 2 → ∀ (hk : k ≤ m) (a : F) (g : A.K.fixingSubgroup),
        (ZMod.castHom (pow_dvd_pow 2 hk) (ZMod (2^k))).mapMatrix
          (L (SemidirectProduct.inl a * SemidirectProduct.inr g)) = (M.level k x).P a := by
  obtain ⟨L,h₁,h₂,hc⟩ := M.continuous_extension p x m ha
  let l := L.comp A.toSemidirect
  have he (a : F) (g : A.K.fixingSubgroup) :
      l (SemidirectProduct.inl a * SemidirectProduct.inr g) =
        L (SemidirectProduct.inl a * SemidirectProduct.inr (A.toStabilizer g)) := by
    simp only [l,MonoidHom.comp_apply,toSemidirect,map_mul,SemidirectProduct.map_inl,
      SemidirectProduct.map_inr,MonoidHom.id_apply]
  refine ⟨l,fun a => h₁ a,fun g => h₂ (A.toStabilizer g),?_,fun k hk hm a g => ?_⟩
  · simp_rw [he]
    exact hc.comp (continuous_fst.prodMk (A.continuous_toStabilizer.comp continuous_snd))
  rw [he]
  exact M.extension_low p x m L h₁ (fun u => (h₂ u).1) hk hm _ _

end PacketField
end
end ZilberPink.Trace.Markings
