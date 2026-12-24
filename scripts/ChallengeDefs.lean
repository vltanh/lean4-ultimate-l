module

public meta import Lean.Elab.Command
import all UltimateL.Basic.Determinacy.BranchContradiction
import all UltimateL.Basic.Determinacy.BranchStages
import all UltimateL.Basic.Determinacy.CofinalEmbeddings
import all UltimateL.Basic.Determinacy.Cones
import all UltimateL.Basic.Determinacy.Construction
import all UltimateL.Basic.Determinacy.ContinuouslyIllfounded
import all UltimateL.Basic.Determinacy.CopyMaps
import all UltimateL.Basic.Determinacy.Elastic
import all UltimateL.Basic.Determinacy.ElementaryHulls
import all UltimateL.Basic.Determinacy.ExtenderUltrapower
import all UltimateL.Basic.Determinacy.Extenders
import all UltimateL.Basic.Determinacy.Games
import all UltimateL.Basic.Determinacy.Heights
import all UltimateL.Basic.Determinacy.HomogeneousUB
import all UltimateL.Basic.Determinacy.HullsInV
import all UltimateL.Basic.Determinacy.InductiveSets
import all UltimateL.Basic.Determinacy.Interleaving
import all UltimateL.Basic.Determinacy.Iterations
import all UltimateL.Basic.Determinacy.Ladders
import all UltimateL.Basic.Determinacy.LevelUltrapowers
import all UltimateL.Basic.Determinacy.LevelWitness
import all UltimateL.Basic.Determinacy.MartinSteel
import all UltimateL.Basic.Determinacy.MartinSteelInV
import all UltimateL.Basic.Determinacy.MeasureChoice
import all UltimateL.Basic.Determinacy.ModelEmbeddings
import all UltimateL.Basic.Determinacy.Models
import all UltimateL.Basic.Determinacy.RealizedCopies
import all UltimateL.Basic.Determinacy.Rounds
import all UltimateL.Basic.Determinacy.SeedMeasures
import all UltimateL.Basic.Determinacy.SequenceRecursion
import all UltimateL.Basic.Determinacy.Stretching
import all UltimateL.Basic.Determinacy.TallLevels
import all UltimateL.Basic.Determinacy.Types
import all UltimateL.Basic.Determinacy.UltrapowerLos
import all UltimateL.Basic.Determinacy.UltrapowerModel
import all UltimateL.Basic.Determinacy.Wadge
import all UltimateL.Basic.Determinacy.WadgeOrder
import all UltimateL.Basic.Forcing.Absorption
import all UltimateL.Basic.Forcing.BethFixed
import all UltimateL.Basic.Forcing.BoxExtension
import all UltimateL.Basic.Forcing.Closed
import all UltimateL.Basic.Forcing.Descent
import all UltimateL.Basic.Forcing.Distributive
import all UltimateL.Basic.Forcing.Evaluate
import all UltimateL.Basic.Forcing.Extension
import all UltimateL.Basic.Forcing.ExtensionAxioms
import all UltimateL.Basic.Forcing.ExtensionZFC
import all UltimateL.Basic.Forcing.Filter
import all UltimateL.Basic.Forcing.GenericExtension
import all UltimateL.Basic.Forcing.Iteration
import all UltimateL.Basic.Forcing.LevyCollapse
import all UltimateL.Basic.Forcing.NameRank
import all UltimateL.Basic.Forcing.Names
import all UltimateL.Basic.Forcing.Ordinals
import all UltimateL.Basic.Forcing.Quotient
import all UltimateL.Basic.Forcing.Relation
import all UltimateL.Basic.Forcing.SetExtension
import all UltimateL.Basic.Forcing.SmallExtensions
import all UltimateL.Basic.Forcing.SmallForcing
import all UltimateL.Basic.Forcing.SymmetricCollapse
import all UltimateL.Basic.Forcing.Transfer
import all UltimateL.Basic.SetTheory.Axioms
import all UltimateL.Basic.SetTheory.BethFixed
import all UltimateL.Basic.SetTheory.Cardinals
import all UltimateL.Basic.SetTheory.Choice
import all UltimateL.Basic.SetTheory.ClassReflection
import all UltimateL.Basic.SetTheory.ClassStructure
import all UltimateL.Basic.SetTheory.Closure
import all UltimateL.Basic.SetTheory.Club
import all UltimateL.Basic.SetTheory.Collapse
import all UltimateL.Basic.SetTheory.Constructible
import all UltimateL.Basic.SetTheory.ConstructibleCodes
import all UltimateL.Basic.SetTheory.ConstructibleModel
import all UltimateL.Basic.SetTheory.Definability
import all UltimateL.Basic.SetTheory.DefnAttr
import all UltimateL.Basic.SetTheory.Delta0
import all UltimateL.Basic.SetTheory.Delta0Embeddings
import all UltimateL.Basic.SetTheory.DerivedMeasures
import all UltimateL.Basic.SetTheory.Elementary
import all UltimateL.Basic.SetTheory.EndEmbedding
import all UltimateL.Basic.SetTheory.Hessenberg
import all UltimateL.Basic.SetTheory.InnerMeasures
import all UltimateL.Basic.SetTheory.LargeCardinals
import all UltimateL.Basic.SetTheory.Levy
import all UltimateL.Basic.SetTheory.LevyAbsoluteness
import all UltimateL.Basic.SetTheory.Lift
import all UltimateL.Basic.SetTheory.Magidor
import all UltimateL.Basic.SetTheory.Measures
import all UltimateL.Basic.SetTheory.ModelsOfZFC
import all UltimateL.Basic.SetTheory.Mostowski
import all UltimateL.Basic.SetTheory.Naturals
import all UltimateL.Basic.SetTheory.OrderType
import all UltimateL.Basic.SetTheory.Ordinals
import all UltimateL.Basic.SetTheory.RankAlgebra
import all UltimateL.Basic.SetTheory.Recursion
import all UltimateL.Basic.SetTheory.ReflectingExtension
import all UltimateL.Basic.SetTheory.Reflection
import all UltimateL.Basic.SetTheory.Satisfaction
import all UltimateL.Basic.SetTheory.SetModels
import all UltimateL.Basic.SetTheory.Sets
import all UltimateL.Basic.SetTheory.Skolem
import all UltimateL.Basic.SetTheory.SmallSets
import all UltimateL.Basic.SetTheory.Stationary
import all UltimateL.Basic.SetTheory.Submodel
import all UltimateL.Basic.SetTheory.Supercompact
import all UltimateL.Basic.SetTheory.Uniform
import all UltimateL.Basic.SetTheory.UniformAttr
import all UltimateL.Basic.SetTheory.UniformRecursion
import all UltimateL.Basic.SetTheory.WoodinEmbeddings
import all UltimateL.Basic.SetTheory.WoodinLimit
import all UltimateL.Basic.StationaryTower.Defs
import all UltimateL.Basic.StationaryTower.EndExtension
import all UltimateL.Basic.StationaryTower.ExistsCollapse
import all UltimateL.Basic.StationaryTower.GenericUltrapower
import all UltimateL.Basic.StationaryTower.ImageOfTrees
import all UltimateL.Basic.StationaryTower.InternalCollapse
import all UltimateL.Basic.StationaryTower.MeasureTransfer
import all UltimateL.Basic.StationaryTower.Normality
import all UltimateL.Basic.StationaryTower.OmegaClosed
import all UltimateL.Basic.StationaryTower.Ordinals
import all UltimateL.Basic.StationaryTower.SmallTowers
import all UltimateL.Basic.StationaryTower.SymmetricExtension
import all UltimateL.Basic.StationaryTower.Transfer
import all UltimateL.Basic.StationaryTower.WellFounded
import all UltimateL.Basic.StationaryTower.WoodinCapturing
import all UltimateL.Basic.Ultrapower.Los
import all UltimateL.Basic.UniversallyBaire.Absoluteness
import all UltimateL.Basic.UniversallyBaire.Agreement
import all UltimateL.Basic.UniversallyBaire.BranchMeasures
import all UltimateL.Basic.UniversallyBaire.ClosedForcing
import all UltimateL.Basic.UniversallyBaire.Closure
import all UltimateL.Basic.UniversallyBaire.CollapseReduction
import all UltimateL.Basic.UniversallyBaire.CountableSystem
import all UltimateL.Basic.UniversallyBaire.Defs
import all UltimateL.Basic.UniversallyBaire.ExistsTrees
import all UltimateL.Basic.UniversallyBaire.Flip
import all UltimateL.Basic.UniversallyBaire.GenericPoints
import all UltimateL.Basic.UniversallyBaire.InitialTrees
import all UltimateL.Basic.UniversallyBaire.MartinSolovay
import all UltimateL.Basic.UniversallyBaire.MeasureSystem
import all UltimateL.Basic.UniversallyBaire.OfTrees
import all UltimateL.Basic.UniversallyBaire.Pi2
import all UltimateL.Basic.UniversallyBaire.Preservation
import all UltimateL.Basic.UniversallyBaire.RealQuantifiers
import all UltimateL.Basic.UniversallyBaire.SmallExtensionMeasures
import all UltimateL.Basic.UniversallyBaire.SystemTrees
import all UltimateL.Basic.UniversallyBaire.Threads
import all UltimateL.Basic.UniversallyBaire.Trees
import all UltimateL.External.Larson.Agreement
import all UltimateL.External.Steel.GenericEmbedding
import all UltimateL.External.Woodin.Defs
import all UltimateL.External.Woodin.Sealing
import all UltimateL.External.Woodin.WeakSealing
import all UltimateL.MainResults
import all UltimateL.Section2.Capturing
import all UltimateL.Section2.Cofinality
import all UltimateL.Section2.Collapse
import all UltimateL.Section2.Covering
import all UltimateL.Section2.DirectArgument
import all UltimateL.Section2.Equality
import all UltimateL.Section2.ExistsFrame
import all UltimateL.Section2.Frame
import all UltimateL.Section2.KeyUltrapower
import all UltimateL.Section2.MainTheorem
import all UltimateL.Section2.Poset
import all UltimateL.Section2.SelfGeneric
import all UltimateL.Section2.Theorem2_1
import all UltimateL.Section2.Transfer
import all UltimateL.Section3.Closure
import all UltimateL.Section3.Conjecture
import all UltimateL.Section3.Inclusion
import all UltimateL.Section3.Sealing
import all UltimateL.Section3.Sealing2

/-!
# The definitions behind the main results

Run with `lake env lean scripts/ChallengeDefs.lean` after `lake build`. It writes to `.lake/challenge_defs.tsv` the definitions of the library
that the statements of the main results use, directly or through other definitions, each with its module. `scripts/make_challenge.py` copies
them into the Challenge.
-/

open Lean Elab Command

/-- The main results. -/
meta def mainResults : List Name :=
  [`SetModel.exists_isGenExt, `SetModel.IsGenExt.exists_equiv_of, `UltimateL.main_theorem2_1, `UltimateL.main_towerSealing_full,
    `UltimateL.main_theorem3_4, `UltimateL.theorem3_7, `UltimateL.corollary3_8, `UltimateL.not_isUltimateL_of_weakExtender,
    `UltimateL.corollary3_9]

/-- Whether `n` is declared in the library. -/
meta def inLibrary (env : Environment) (n : Name) : Bool :=
  match env.getModuleIdxFor? n with
  | some i => (`UltimateL).isPrefixOf env.header.moduleNames[i.toNat]!
  | none => false

/-- The constants that the statement of `n` uses, or its value if it is a definition. -/
meta def used (env : Environment) (root : Bool) (n : Name) : Array Name :=
  match env.find? n with
  | some (.defnInfo d) => d.type.getUsedConstants ++ d.value.getUsedConstants
  | some (.inductInfo i) => i.type.getUsedConstants ++ i.ctors.toArray
  | some (.opaqueInfo d) => d.type.getUsedConstants ++ d.value.getUsedConstants
  | some c => if root || c.isCtor then c.type.getUsedConstants else c.type.getUsedConstants
  | none => #[]

run_cmd do
  let env ← getEnv
  let mut seen : NameSet := {}
  let mut stack : List (Name × Bool) := mainResults.map (·, true)
  let mut rows : Array String := #[]
  while true do
    match stack with
    | [] => break
    | (n, root) :: rest =>
      stack := rest
      if seen.contains n || !inLibrary env n then continue
      seen := seen.insert n
      let kind := if env.isProjectionFn n || n.isInternalDetail || Meta.isMatcherCore env n then "generated" else match env.find? n with
        | some (.defnInfo _) => "def" | some (.thmInfo _) => "theorem" | some (.inductInfo _) => "inductive"
        | some (.ctorInfo _) => "constructor" | some (.recInfo _) => "recursor" | some (.axiomInfo _) => "axiom"
        | _ => "other"
      unless root do
        let m := env.header.moduleNames[(env.getModuleIdxFor? n).get!.toNat]!
        rows := rows.push s!"{kind}\t{n}\t{m}"
      stack := (used env root n).toList.map (·, false) ++ stack
  IO.FS.writeFile ".lake/challenge_defs.tsv" ("\n".intercalate rows.toList ++ "\n")
  logInfo m!"{rows.size} constants"
