package Example

object TypDemo {

  import Preamble.*

  type `false` = Boolean

  type tFalse = `false`

  type idFn = Boolean => Boolean

  type get1st = Boolean => Boolean => Boolean

  type apply1stOn2ndFn = (Boolean => Boolean) => Boolean => Boolean

  object InDSub {

    type boolType = { type Only = Boolean }

    type fnType = { type Only = idFn }

    type boundedMember = { type Only >: Nothing <: Boolean }

    type lowerBoundedMember = { type Only >: Boolean }

    type abstractMember = { type Only }

    type dependentId = (x: abstractMember) => x.Only => x.Only

    type dependentType = (x: abstractMember) => { type Only = x.Only }

    type capturedId = (x: abstractMember) => abstractMember => x.Only => x.Only

    type boundedDependentId = (x: boundedMember) => x.Only => Boolean

    type selectedBool = TrmDemo.InDSub.boolType.Only

    type selectedFn = TrmDemo.InDSub.fnType.Only
  }

  object InSysDDiamond {

    type aAnd = Boolean & idFn
    type aOr = Boolean | idFn
    type b1 = aOr | InDSub.boolType
    type b2 = aOr | get1st

    // A common carrier keeps the shared bounds available on a union-valued path.
    trait HasType {
      type Only >: aAnd <: b1 | b2
    }

    type m1 = HasType { type Only >: Boolean <: b1 }
    type m2 = HasType { type Only >: idFn <: b2 }
    type mAnd = m1 & m2
    type mOr = m1 | m2
    type mergedAnd = HasType { type Only >: aOr <: b1 & b2 }
    type mergedOr = HasType

    type f1 = Boolean => b1
    type f2 = idFn => b2
    type fnAnd = f1 & f2
    type fnOr = f1 | f2
    type wideMeetResult = aOr => b1 & b2
    type wideJoinResult = aOr => b1 | b2

    type depCov = (x: m1) => x.Only
    type memberFns = (m1 => b1) & (m2 => b2)
    type depAnd = depCov & (m2 => b2)
    type depOr = depCov | (m2 => b2)
    type depWide = (x: mOr) => x.Only

    type depContra = (x: m1) => x.Only => Boolean
    type depInv = (x: m1) => HasType { type Only = x.Only }
    type depContraInv = (x: m1) => ({ type Only = x.Only }) => Boolean
    type depSelf = InDSub.dependentId

    type badMember = InDSub.boolType & InDSub.fnType
    type conflictingFns = (Boolean => InDSub.boolType) & (Boolean => InDSub.fnType)
    type nestedBoolType = InDSub.boolType & { type Only = InDSub.boolType }
    type dependentOverload = (Any => Boolean) & ((a: InDSub.boolType) => a.Only)
  }
}
